"""Audit the pinned project, the source language subset and the reported axioms.
Private archive check. It complements Lean's build and fresh kernel replay.
Technical work by ChatGPT/Codex. Directed by Willy Nilsson.
"""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess
import sys
import json

EXPECTED = [
  "OrderedProducts.row",
  "OrderedProducts.reverse_overlap",
  "OrderedProducts.pair_gain",
  "OrderedProducts.block",
  "OrderedProducts.select_sign",
  "OrderedProducts.visits_cons",
  "OrderedProducts.visits_pos",
  "OrderedProducts.reach",
  "OrderedProducts.ordered_products",
  "OrderedProducts.credit_lb",
  "OrderedProducts.signed_choice_bound",
  "OrderedProducts.loss_mul",
  "OrderedProducts.loss_word",
  "OrderedProducts.card_box",
  "OrderedProducts.overlap_box",
  "OrderedProducts.lift_loss",
  "OrderedProducts.folner_digits",
  "OrderedProducts.count_products",
  "OrderedProducts.ordered_folner",
  "OrderedProducts.full_statement"
]
EXPECTED += [
  "WeightedCollection.ev_nil",
  "WeightedCollection.ev_cons",
  "WeightedCollection.ev_append",
  "WeightedCollection.mass_nil",
  "WeightedCollection.mass_cons",
  "WeightedCollection.mass_append",
  "WeightedCollection.charge_nn",
  "WeightedCollection.mass_nn",
  "WeightedCollection.charge_cross",
  "WeightedCollection.charge_scale",
  "WeightedCollection.mass_scale",
  "WeightedCollection.move",
  "WeightedCollection.extract",
  "WeightedCollection.charge_base",
  "WeightedCollection.monotone_base",
  "WeightedCollection.base_estimate",
  "WeightedCollection.sort_aux",
  "WeightedCollection.mass_count",
  "WeightedCollection.full_statement",
  "LeadingBrackets.ev_nil",
  "LeadingBrackets.ev_cons",
  "LeadingBrackets.ev_append",
  "LeadingBrackets.heavy_nil",
  "LeadingBrackets.heavy_cons",
  "LeadingBrackets.heavy_append",
  "LeadingBrackets.lead_nil",
  "LeadingBrackets.lead_append",
  "LeadingBrackets.pow_step",
  "LeadingBrackets.conjugate_one",
  "LeadingBrackets.conjugate_term",
  "LeadingBrackets.conj_list",
  "LeadingBrackets.single",
  "LeadingBrackets.pairs_cons",
  "LeadingBrackets.bracket_aux",
  "LeadingBrackets.full_statement",
  "LeadingBrackets.expansion",
  "LeadingBrackets.commute_retained",
  "LeadingBrackets.peel",
  "LeadingBrackets.residual",
  "LeadingBrackets.Regime.wrap",
  "LeadingBrackets.Regime.wrap_signed",
  "LeadingBrackets.Regime.isCentral",
  "LeadingBrackets.Regime.before_sorting",
  "LeadingBrackets.Regime.full_statement"
]
EXPECTED += [
  "BlockCoding.reassemble",
  "BlockCoding.same_record",
  "BlockCoding.endpoint_bound",
  "BlockCoding.fibre_bound",
  "BlockCoding.concatenate",
  "BlockCoding.one_more",
  "BlockCoding.upper_corner",
  "BlockCoding.counter_image",
  "BlockCoding.log_cost"
]
EXPECTED += [
  "RatioRank.same_ker",
  "RatioRank.one_more",
  "RatioRank.general_count",
  "RatioRank.pair_bound",
  "RatioRank.full_statement",
  "RatioRank.projection"
]
TOOLCHAIN = 'leanprover/lean4:v4.33.1'
MATHLIB = '0df444a360eaa60ab8c11dca51a86af692955474'
AXIOMS = {'propext','Classical.choice','Quot.sound'}
ROOT = Path(__file__).resolve().parent

def require(c, label):
    if not c:
        raise ValueError(label)

def codecheck(src):
    # This is an extra source screen. A regular expression is no kernel.
    patterns=[r'\b(sorry|sorryAx|admit|axiom|unsafe|partial|native_decide|run_tac|run_elab|implemented_by|extern|set_option)\b',
              r'(?m)^\s*#(eval|run|compile|reduce)\b',
              r'(?m)^\s*import (?!Mathlib\.|(?:OrderedProducts|WeightedCollection|LeadingBrackets|Residual|SortedResidual|BlockCoding|RatioRank)\s)']
    for p in patterns:
        m=re.search(p,src)
        require(m is None, 'disallowed construct '+str(m))

def checkreports(data):
    found={t:set() for t in re.findall(r"'([\w.]+)' does not depend on any axioms",data)}
    for t, items in re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]",data):
        ss={a.strip() for a in items.split(',') if a.strip()}
        require(ss <= AXIOMS, (t, sorted(ss)))
        found[t]=ss
    require(set(found)==set(EXPECTED),('declarations', set(EXPECTED)-set(found),set(found)-set(EXPECTED)))
    print('Axiom lists checked:',len(found),'declarations.',sorted(set.union(*found.values())))

def negative_controls(clean):
    for x in ['\nsorry','\naxiom bad : False','\nunsafe def bad := 0','\nnative_decide','\nimport Other\n']:
        try: codecheck(clean+x)
        except ValueError: pass
        else: raise ValueError('source screen failed a negative control')
    print('Five negative controls passed for the source screen.')
def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--report',type=Path)
    parser.add_argument('--check-deps',action='store_true')
    a=parser.parse_args()
    require((ROOT/'lean-toolchain').read_text().strip()==TOOLCHAIN, 'toolchain')
    lock=json.loads((ROOT/'lake-manifest.json').read_text())
    require([d['rev'] for d in lock['packages'] if d['name']=='mathlib']==[MATHLIB], 'mathlib revision')
    if a.check_deps:
        for d in lock['packages']:
            repo=ROOT/'.lake'/'packages'/d['name']
            commit=subprocess.check_output(['git','-C',str(repo),'rev-parse','HEAD'],text=True).strip()
            require(commit==d['rev'],d['name'])
            subprocess.run(['git','-C',str(repo),'diff','--quiet','HEAD','--'],check=True)
            print(d['name'],commit)
    for name in ['OrderedProducts.lean', 'WeightedCollection.lean', 'LeadingBrackets.lean', 'Residual.lean', 'SortedResidual.lean', 'BlockCoding.lean', 'RatioRank.lean'] + ['Target.lean','lake-manifest.json','lakefile.toml','lean-toolchain']:
        data=(ROOT/name).read_bytes()
        print(hashlib.sha256(data).hexdigest(), name)
        if name.endswith('.lean'):codecheck(data.decode())
    negative_controls((ROOT/'OrderedProducts.lean').read_text())
    if a.report:checkreports(a.report.read_text())

if __name__=='__main__':main()

