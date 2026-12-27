"""Screen public bibliographic metadata for closely related statements.

Run with a directory containing the JSON responses. --download retrieves
a fresh set of public metadata in that directory. Query rankings change.
No authentication, unpublished data or manuscript input is needed.
"""
import argparse
import collections
import html
import json
import re
from pathlib import Path
from urllib.parse import quote
from urllib.request import urlopen

queries = {"reset": "stochastic resetting", "optimal": "optimal resetting",
           "restart": "first passage restart", "transition": "resetting transition",
           "brownian": "stochastic resetting Brownian"}
urls = {"crossref-"+k+".json":
        "https://api.crossref.org/works?query.title="+quote(q)+"&rows=1000&select=DOI,title,published,abstract"
        for k, q in queries.items()}
urls["europepmc-reset.json"] = (
    "https://www.ebi.ac.uk/europepmc/webservices/rest/search?query=" +
    quote('"stochastic resetting" OR "optimal resetting" OR "first passage under restart"') +
    "&format=json&pageSize=1000&resultType=core")

def clean(t):
    return " ".join(html.unescape(re.sub(r"<[^>]+>", " ", t or "")).split())

def records(file):
    data = json.loads(file.read_text())
    if file.name.startswith("crossref"):
        return [(s.get("DOI",""), clean(' '.join(s.get("title", []))), clean(s.get("abstract")))
                for s in data["message"]["items"]]
    return [(s.get("doi", ""), clean(s.get("title")), clean(s.get("abstractText")))
            for s in data["resultList"]["result"]]

topics = {
    "competing": r"coexisten|multipl\w* (?:local |global |positive |coexisting |competing )*(?:minim|optim|extrem|transition)|arbitrarily many|number of (?:local |global |positive |distinct )*(?:minim|optim|extrem|stationary points|wells)|[23] (?:local |global )*minim|(?:two|many|several) (?:local |global |distinct |different |positive |coexisting |competing )*(?:optim|minim|extrem)|(?:two|double)[- ]well|first[- ]order (?:phase )?transition|discontinuous (?:phase )?transition|re.entrant|bistab|tricritical",
    "geometry": r"\b(?:trees?|branches?|graphs?)\b|cayley|junction|comb[- ](?:like|structure|model|graph|lattice|geometr)|branched|metric graph|star graph|y.shaped|kirchhoff|speed measure|speed density|diffusivity contrast",
    "optimisation": r"critical expon|upper bound on the number|one.dimensional confining|prescrib\w* (?:optimal|resetting|restart)|optimal (?:heterogen|density|diffusivity)|transition point|two (?:optimal|critical)|non[- ]?monoton\w* (?:function of |dependence on )?(?:the )?(?:poisson |stochastic )?(?:reset|restart)|continuous onset|unique (?:positive |global )*(?:minim|optimal)|shar[p] (?:bound|threshold)|sharpness"
}

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path)
    p.add_argument("--download", action="store_true")
    p.add_argument("--all", action="store_true", help="List all topic-filtered restart records")
    args = p.parse_args()
    args.directory.mkdir(exist_ok=True, parents=True)
    merged = {}
    for f, url in urls.items():
        file = args.directory / f
        if args.download:
            with urlopen(url, timeout=100) as response:
                file.write_bytes(response.read())
        rows = records(file)
        print(file.name, len(rows), "rows,", sum(bool(a) for d,t,a in rows), "abstracts")
        for d,t,a in rows:
            key = d.strip().casefold() if d else "title:"+t.casefold()
            if key not in merged or len(a)>len(merged[key][1]):
                merged[key]=(t,a)
    print(len(merged), "keys,", sum(bool(a) for t,a in merged.values()), "with abstracts")
    counts = collections.Counter()
    for key,(t,a) in sorted(merged.items()):
        body = t+" "+a
        if not re.search(r"\b(?:resetting|resets?|restart(?:s|ing|ed)?)\b", body, re.I):
            continue
        if not re.search(r"first[- ]passage|stochastic reset|poisson|diffus|search proces|random walk|brownian|mean (?:completion|hitting)|optimal (?:reset|restart)|search time|resetting rates?",body,re.I):
            continue
        counts["topic"]+=1
        hits=[name for name,pat in topics.items() if re.search(pat,body,re.I)]
        if hits:
            counts.update(hits)
            counts["any"]+=1
        if hits or args.all:
            print(",".join(hits) if hits else "topic", key, t)
    print(dict(counts))

if __name__=="__main__":
    main()
