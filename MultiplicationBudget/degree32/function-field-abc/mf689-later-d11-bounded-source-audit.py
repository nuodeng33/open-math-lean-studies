from pathlib import Path
root=Path(__file__).resolve().parent
prefixes={647:"lt",648:"eq",649:"eq",650:"eq",651:"gt",652:"gt",653:"gt",654:"gt"}
for n,w in prefixes.items():
 p,=root.glob(f"mf{n}-*.py")
 s=p.read_text()
 assert "mf517-double-early-geometric-poles.py" in s
 assert f"tables['{w}']" in s
 print(n,w,'depends on unchanged leading table',flush=True)
assert (root/'replay-pzero-runit-double-early-511.sh').is_file()
print('LATER_D11_BOUNDED_PR_TRANSFER_AUDITED',flush=True)
