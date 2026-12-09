from pathlib import Path
root=Path('/tmp/mf25-function-field-repo/MultiplicationBudget/degree32/function-field-abc')
__file__=root/'mf25-critical-prefix-project.py'
code=__file__.read_text().split('U0,U1=U0//g1,U1//g1')[0]
exec(code)
print('cancelled gcd',g1.degrees(),'unguarded remainder',sat(g1,guard).degrees())
