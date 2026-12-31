"""Compare newly generated standard output with short public test vectors."""
from pathlib import Path
from hashlib import sha256
import csv, sys
def check(key, output):
    with Path(__file__).with_name("expected.csv").open(encoding="utf8", newline="") as f:
        rows=list(csv.DictReader(f))
    if len(rows)!=11 or len({r["test"] for r in rows})!=11:
        raise ValueError("expectation table")
    row,=[r for r in rows if r["test"]==key]
    data=output.replace(b"\r\n",b"\n")
    digest=sha256(data).hexdigest()
    if len(data)!=int(row["stdout_bytes_lf"]) or digest!=row["stdout_sha256_lf"]:
        raise ValueError("unexpected output for "+key)
    print("OUTPUT",key,len(data),digest,flush=True)
if __name__=="__main__":
    check(sys.argv[1],Path(sys.argv[2]).read_bytes())
