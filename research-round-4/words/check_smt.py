"""Check a saved seven-run SMT query with the independent cvc5 proof checker."""
import sys
import cvc5

solver = cvc5.Solver()
solver.setOption("produce-proofs","true")
solver.setOption("check-proofs","true")
parser = cvc5.InputParser(solver)
parser.setFileInput(cvc5.InputLanguage.SMT_LIB_2_6,sys.argv[1])
symbols = parser.getSymbolManager()
print("cvc5",solver.getVersion(),flush=True)
checks=0
while not parser.done():
    cmd = parser.nextCommand()
    if cmd.isNull():
        break
    reply = cmd.invoke(solver,symbols)
    if reply.strip():
        print(reply.strip(),flush=True)
    if cmd.getCommandName()=="check-sat":
        checks+=1
        if reply.strip()!="unsat":
            raise SystemExit(1)
if checks!=1:
    raise ValueError(f"expected one check-sat command, got {checks}")
