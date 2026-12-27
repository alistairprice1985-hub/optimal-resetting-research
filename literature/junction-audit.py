"""Recount the public search ledger and find records for a new terminology check.

Examples:
    python3 junction-audit.py
    python3 junction-audit.py 'critical points|zeros|stationary rates'
    python3 junction-audit.py -i Scite 'interval|tree|branch|multiple'
    python3 junction-audit.py --scope all 'Regge|dissipative|resetting'
Rows contain bibliographic metadata only. To rerun a search, copy its query
to the named index. Retrieval, rank and result limits will change.
"""
import argparse
import collections
import csv
from pathlib import Path
import re

root=Path(__file__).resolve().parent

def load(filename):
    with (root/filename).open(encoding="utf8",newline="") as f:
        return list(csv.DictReader(f,delimiter="\t"))

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("pattern",nargs="?",help="Regular expression on title or URL")
    p.add_argument("-i","--index",action="append",help="Show only these indexes")
    p.add_argument("--scope",choices=("junction","fixed","all"),default="junction",
                   help="Choose the original ledger, the fixed-geometry supplement or both")
    args=p.parse_args()
    groups=["junction","fixed"] if args.scope=="all" else [args.scope]
    queries=[q for group in groups for q in load(group+"-queries.tsv")]
    hits=[q for group in groups for q in load(group+"-titles.tsv")]
    query={q["key"]:q for q in queries}
    if len(query)!=len(queries): raise ValueError("Duplicate query key")
    recorded=collections.Counter(h["key"] for h in hits)
    if recorded.keys()-query.keys(): raise ValueError("Orphaned record")
    for q in queries:
        if recorded[q["key"]]!=int(q["distinct"]) or int(q["rows"])<int(q["distinct"]):
            raise ValueError(q["key"])
    print("Index, queries, retrieved rows including retries, query-key pairs, distinct URL or fallback keys")
    for index in sorted({q["index"] for q in queries}):
        if args.index and index not in args.index:continue
        keys={q["key"] for q in queries if q["index"]==index}
        uniq={h["url"] or h["title"] for h in hits if h["key"] in keys}
        print(index,len(keys),sum(int(query[k]["rows"]) for k in keys),sum(recorded[k] for k in keys),len(uniq))
        for k in sorted(keys):
            t=query[k]["reported_total"]
            if t and recorded[k]<int(t):print("  partial",k,recorded[k],"of",t)
    print("Query records by source. Do not add these counts to estimate distinct papers.")
    if not args.pattern:return
    rx=re.compile(args.pattern,re.I)
    entries={}
    for hit in hits:
        k=hit["key"]
        if args.index and query[k]["index"] not in args.index:continue
        key=hit["url"] or hit["title"]
        if not rx.search(hit["title"]+" "+key):continue
        if key not in entries:entries[key]=(hit["title"],[])
        entries[key][1].append(k)
    for key,(title,keys) in entries.items():
        print(",".join(keys),title,key,sep="\t")

if __name__=="__main__":
    main()

