"""Compare both Table 2 records with the unmodified data ZIP from Zenodo 25255651."""
import hashlib
import json
from pathlib import Path
import sys
import zipfile

ARCHIVE = "1fa89974ebfb196acfba09fdd0ee7e9e1898ce6c30d654235ed87de6b06e0260"
DIRECTORY = "sphere-packing-dimension-4-data/certificates/pairs/25-24/"
ROWS = ("2.322-2.332", "2.342-2.35194")
FIELDS = ("units", "n", "h", "b", "w")


def check(path):
    headers = Path(__file__).resolve().parent / "scalar/windows.txt"
    expected = json.loads(headers.read_bytes())
    if set(expected) != set(ROWS):
        raise SystemExit("Wrong set of Table 2 rows")
    digest = hashlib.sha256()
    with path.open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            digest.update(block)
    if digest.hexdigest() != ARCHIVE:
        raise SystemExit("SHA-256 mismatch for the Zenodo data ZIP")
    with zipfile.ZipFile(path) as archive:
        for row in ROWS:
            name = DIRECTORY + "pole_" + row + ".json"
            raw = archive.read(name)
            data = json.loads(raw)
            actual = {key: data[key] for key in FIELDS}
            actual["sha256"] = hashlib.sha256(raw).hexdigest()
            if json.dumps(expected[row], sort_keys=True) != json.dumps(actual, sort_keys=True):
                raise SystemExit(f"Digest or header mismatch for {name}")
            print(actual["sha256"], name)
    print("PASS Zenodo 25255651 data ZIP, two member digests and headers")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Use python3 -IBS check_windows.py /path/to/sphere-packing-dimension-4-data.zip")
    check(Path(sys.argv[1]))
