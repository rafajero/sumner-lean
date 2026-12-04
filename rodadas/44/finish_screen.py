"""Apply the adjacent-pivot test to all residuals, then recognize the published caterpillar cases."""
import argparse
import csv
from collections import Counter
from pathlib import Path
import census13 as census
import arc_screen

HERE=Path(__file__).resolve().parent

def run():
    with (HERE/'score_gaps.csv').open() as f: rows=list(csv.reader(f))
    header=rows.pop(0); summary=[]; outside=[]
    for raw in rows:
        row=list(raw);row[0]=int(row[0]);row[5]=int(row[5]);row[4]=int(row[4]);row[3]=int(row[3]); status,witness=arc_screen.classify(row)
        arcs=[tuple(map(int,z.split('>'))) for z in row[2].split()]
        known=census.deep.base.caterpillar_profile(census.deep.base.adjacency(13,arcs))[-1]
        summary.append((row[1],status,known))
        if witness is not None: outside.append(witness)
    print(Counter(s for _,s,_ in summary),'outside after caterpillar recognition:',sum(s=='outside' and not k for _,s,k in summary),flush=True)
    return {'arc_verdicts.csv':census.csv_table(('canonical','arc_verdict','published_caterpillar'),summary),
            'arc_gaps.csv':census.csv_table(header+['four_costs_by_arc','exact_hall_shortage_by_arc','host_outmasks_hex'],outside)}

if __name__=='__main__':
    parser=argparse.ArgumentParser();group=parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--write',action='store_true');group.add_argument('--check',action='store_true');args=parser.parse_args()
    for name,content in run().items():
        if args.write: (HERE/name).write_text(content)
        else: assert (HERE/name).read_text()==content,name
