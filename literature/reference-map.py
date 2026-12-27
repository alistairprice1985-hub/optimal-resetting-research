"""Check all reference keys and regenerate the Y-tree citation map."""
from pathlib import Path
import re
from collections import defaultdict

here = Path(__file__).resolve().parent
root, src = here.parent, here.parent/"junction"
body, cites = {}, defaultdict(list)

def read(path):
    path = path.resolve()
    if path in body:
        raise ValueError(f"duplicate input of {path.name}")
    body[path] = path.read_text(encoding="utf-8")
    return re.sub(r"\\input\{([^}]+)\}",lambda m: read((src/m[1]).with_suffix(".tex")),body[path])

paper = read(src/"junction.tex")
refs = paper.split(r"\begin{thebibliography}")[1].split(r"\end{thebibliography}")[0]
groups = 0
for path,text in body.items():
    for match in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}",text):
        line = text[:match.start()].count("\n")+1
        groups += 1
        link = f"[{path.stem} line {line}](../{path.relative_to(root).as_posix()}#L{line})"
        for key in match[1].split(","):
            cites[key.strip()].append(link)

rows, used = [], set()
how = {
 "cao":"DataCite and indexed manuscript, including the final question",
 "spanasym":"Pinned GitHub supplement, asymptotic theorem and proof",
 "spanrepo":"Pinned GitHub manuscript", "distributedrepo":"Pinned GitHub manuscript",
 "singer":"Journal metadata and DOI", "dale":"alphaXiv manuscript",
 "he":"DataCite and [primary text, §5 Theorem 3](https://worldresearchstate.com/research/papers/WRS-P009232/v/2/)", "tal":"PubMed Central article",
 "borceadruskin":"Author PDF", "hruscev":"Journal scan including Theorem 1.1",
 "kreinnudelman":"Russian journal scan", "pivovarchik":"Journal scan",
 "dubinin2022":"Crossref and journal abstracts. Full text unavailable",
 "dym":"Secondary citations in Hruščev and Karabash", "fazli":"Crossref and abstract",
 "pap":"Crossref and article", "neumaier":"Crossref and author scan",
}
for idx,item in enumerate(refs.split(r"\bibitem{")[1:],1):
    key, entry = item.split("}",1)
    if key in used or key not in cites:
        raise ValueError(f"duplicate or uncited entry {key}")
    used.add(key)
    url = next(iter(re.findall(r"\\href\{([^}]+)\}",entry)), "")
    ref = f"[{key}]({url})" if url else "Dym and McKean"
    basis = how.get(key)
    if basis is None and "arxiv.org/abs/" in url:
        basis = "arXiv manuscript"
    if basis is None and "doi.org/" in url:
        basis = "Crossref bibliographic record"
    if not basis:
        raise ValueError("supply record for "+key)
    rows.append(f"| {idx} | {ref} | {basis} | {', '.join(cites[key])} |")
if set(cites) != used:
    raise ValueError("missing references "+str(set(cites)-used))
out = f"""# Where the Y-tree paper uses earlier results

The December 2026 revision has {len(rows)} references and {groups} citation groups. Each line link points into the TeX source. The record column identifies the material used to check the citation. Some manuscripts were consulted selectively. A metadata check does not verify a theorem. See [the initial comparison](junction-claims.md) and [the supplement](fixed-claims.md) for the extent of the mathematical comparison and the gaps.

The DOI checks corrected the spelling of Artyom Petrosyan's surname in reference 18. The spelling “Mamquist” in reference 29 follows the registered title.

| No. | Source | Record checked | Where cited |
|---:|---|---|---|
""" + "\n".join(rows) + "\n"
(here/"reference-map.md").write_text(out,encoding="utf-8")
print(len(rows),"entries,",groups,"groups,",sum(map(len,cites.values())),"references to entries")

