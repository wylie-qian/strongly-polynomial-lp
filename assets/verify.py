"""Verify the archived ZIP, its extracted contents, and optional upstream provenance."""
import argparse
import hashlib
import json
from pathlib import Path
from urllib.request import urlopen
from zipfile import ZipFile


ASSETS = Path(__file__).resolve().parent
ZIP = ASSETS / "lp_structure7_proofs_2026_11_26.zip"
STAGE = ASSETS / "stage7"
ZIP_HASH = "f018342b12d2cff24cd8b4995b51dbee0a8c2099e483de42b7f80b2e4ea99739"


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def verify_archive():
    assert sha256(ZIP.read_bytes()) == ZIP_HASH
    with ZipFile(ZIP) as archive:
        manifest = json.loads(archive.read("MANIFEST.json"))["files"]
        names = archive.namelist()
        assert len(names) == len(set(names))
        assert set(names) == set(manifest) | {"MANIFEST.json"}
        for name in names:
            data = archive.read(name)
            assert (STAGE / name).read_bytes() == data, name
            if name in manifest:
                assert manifest[name] == {"bytes": len(data), "sha256": sha256(data)}, name
    print(f"ZIP {ZIP_HASH}; {len(names)} extracted files; {len(manifest)} manifest entries verified.")


def verify_sources():
    sources = json.loads((STAGE / "source_manifest.json").read_bytes())
    prefix = f"https://github.com/openai/math/blob/{sources['commit']}/"
    for item in sources["files"]:
        assert item["url"].startswith(prefix)
        path = item["url"][len(prefix):]
        url = f"https://raw.githubusercontent.com/openai/math/{sources['commit']}/{path}"
        with urlopen(url, timeout=30) as response:
            raw = response.read()
        assert sha256(raw + b"\n") == item["sha256"], item["name"]
        print(f"{sha256(raw)}  {item['name']}")
    print(f"All {len(sources['files'])} archived source digests match the upstream blob plus one LF.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", action="store_true", help="also fetch pinned public sources")
    options = parser.parse_args()
    verify_archive()
    if options.upstream:
        verify_sources()
