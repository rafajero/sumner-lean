"""Prepare the dependency slice needed by Root29.lean from pinned public source files.

Run in a Lean 4.33.1 formal-conjectures environment. No repository changes are made.
"""
import argparse
import hashlib
import re
from pathlib import Path

SHA256 = {
    'h2': '9e18b6e3f1ca7eae95027666160c620017883d91ca2b9d2c4f6bcb9d34390d64',
    'r1': '17f003f78ca93736baf34682496af7b83e470d3bac5ed15e69da02fa0bfa4b1d',
    'sumner': '9db874d0248bc5c4f322a9e4ce9a92a0e2b9c8af7dd7104b0804e2681842ba05',
}
IMPORTS = [
    'Combinatorics.Digraph.Basic','Combinatorics.Digraph.Orientation',
    'Combinatorics.SimpleGraph.Acyclic','Combinatorics.SimpleGraph.Connectivity.Connected',
    'Combinatorics.SimpleGraph.Finite','Combinatorics.SimpleGraph.Metric','Data.Fintype.Card',
    'Data.Fintype.Perm','Data.Real.Basic','Tactic.Choose','Tactic.Convert','Tactic.FinCases',
    'Tactic.Push','Tactic.Ext','Tactic.Tauto','Tactic.Contrapose','Tactic.SplitIfs','Tactic.Ring','Tactic.IntervalCases',
]
R1 = ['not_adj_rev_of_isOrientation','adj_or_rev_of_isOrientation','adj_or_rev_of_isTournament',
      'card_filter_add_card_filter_not_eq','median_right_of_max','exists_median_order','branching_ancestors_comparable']
H2 = ['exists_smallest_subset','online_greedy_out_arborescence','tree_exists_unique_parent',
      'finset_partition_by_sizes','exists_step_of_reflTransGen_step','down_forest_structure',
      'dross_havet_rooted_source','tree_dist_lt_iff_of_adj_root',
      'dross_havet_gamma_lt_of_in_neighbor','dross_havet_embed_of_exists_gamma_le']
DECL = re.compile(r'^(?:(?:noncomputable|private|protected) )*(?:lemma|theorem|def|abbrev|structure) ([\w.]+)',re.M)
RNS = 'OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1'

def body(text, chosen):
    declarations = list(DECL.finditer(text))
    pieces = []
    for index, node in enumerate(declarations):
        if node[1] in chosen:
            stop = declarations[index+1].start() if index+1<len(declarations) else len(text)
            pieces.append(text[node.start():stop].split('\n\nend ')[0].split('\n\nnamespace ')[0].strip())
    assert len(pieces)==len(chosen)
    return '\n\n'.join(pieces)

def run():
    args = argparse.ArgumentParser(description=__doc__)
    for key in SHA256: args.add_argument('--'+key, required=True, type=Path)
    args.add_argument('--out', required=True, type=Path)
    a = args.parse_args()
    src = {}
    for key, wanted in SHA256.items():
        raw=getattr(a,key).read_bytes()
        if hashlib.sha256(raw).hexdigest()!=wanted:
            raise ValueError(f'Unexpected source digest for {key}')
        src[key]=raw.decode()
    a.out.mkdir(parents=True,exist_ok=True)
    target=src['sumner'][src['sumner'].index('def Embeds '):].split('\n\n')[0]
    pre='import FormalConjecturesForMathlib.Combinatorics.Digraph.Tournament\n'
    pre+='\n'.join('import Mathlib.'+m for m in IMPORTS)+'\n\nnamespace SumnerUniversalTournamentConjecture\nopen SimpleGraph Digraph\n'
    pre+=target+'\nend SumnerUniversalTournamentConjecture\n\nnamespace '+RNS+'\nopen SimpleGraph Digraph SumnerUniversalTournamentConjecture\n\n'
    (a.out/'RootPrerequisites.lean').write_text(pre+body(src['r1'],R1)+'\nend '+RNS+'\n')
    h=src['h2'].split('-- Sharpened Dross-Havet (2021)')[0]
    h=h[h.index('namespace ProofWork.'):]
    # The public source opens Stage2 between its fifth and sixth selected lemmas.
    imports='import RootPrerequisites\n\n'+h[:DECL.search(h).start()]
    (a.out/'DrossHavetH2.lean').write_text(imports+body(h,H2)+'\n\nend Stage2\nend ProofWork.DrossHavetStep\n')

if __name__=='__main__':
    run()
