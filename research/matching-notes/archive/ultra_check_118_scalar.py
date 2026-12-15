"""Optional fixed-width scalar tests, NumPy 2.0.2."""
import warnings
import numpy as np
import odd_permutation as op

print(np.__version__)
for value in (2,1):
    expected=op.close_forests(5,(),(),value)
    with warnings.catch_warnings(record=True) as warn:
        warnings.simplefilter('always')
        got=op.close_forests(5,(),(),np.int8(value))
    print('cutoff',value,'expected lengths',tuple(map(len,expected)),
          'got',tuple(map(len,got)), 'warnings',len(warn))
    for seq in got:
        print('label range',min(seq,default=None),max(seq,default=None),
              'correct label set',set(seq)==set(range(len(expected[0]))))
with warnings.catch_warnings(record=True) as warn:
    warnings.simplefilter('always')
    for color in (0,1):
        g=op.build(np.int8(2),[(np.int8(0),np.int8(1),np.int8(color))],np.int8(color))
        assert g==op.build(2,[(0,1,color)],color)
        assert g.project(g.lift([np.int8(0)]))==(0,)
    assert not warn
print('build path OK')

