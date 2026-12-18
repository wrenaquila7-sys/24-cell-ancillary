"""Price polynomial pair. See Li v2 section 7.6, residuals R2,T.
Read the original rational data. No execution of Lean or evaluation of source code.
"""
from pathlib import Path
from fractions import Fraction as F
import re,hashlib
p=Path(__file__).resolve().parents[1]
def get(file):
 s=(p/'li'/file).read_text()
 a=re.findall(r'\((-?\d+/\d+):ℝ\)\s*\*\s*T (\d+) \(unit 0.514846 [xt]\)',s)
 assert [int(k) for v,k in a]==list(range(17))
 return [F(v) for v,k in a]
def coeff(n):return [x-y*n for x,y in zip(get('CountEdgeII.lean'),get('PriceII.lean'))]
