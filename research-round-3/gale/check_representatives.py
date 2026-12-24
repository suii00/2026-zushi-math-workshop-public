"""Kernel-check the explicit 1,535,997 distinct width-tagged prefix identifiers.

The gzip contains exactly one membership bit per permitted width-six prefix.
The audit concerns the witness set itself. Game outcomes on its suffixes still
require a separate reflection proof before the full DFA lower bound follows.
"""
import gzip
import hashlib
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
MASK_HASH = "e628bc666725bd84262d6670f162bd791291233e33940bc7e0243d98536f8f34"
BITS_PER_WORD = 1024
WORDS_PER_GROUP = 32
GROUPS_PER_MODULE = 16


def lean_group(number, words):
    literals = ",\n  ".join(hex(word) for word in words)
    expected = sum(bin(word).count("1") for word in words)
    return f"""def group{number} : List Nat := [
  {literals}]

theorem total{number} : tally 1024 group{number} = {expected} := by decide +kernel

theorem length{number} : group{number}.length = {len(words)} := by decide
"""


def build(after_inventory=None):
    """Build the explicit mask, then optionally check modules importing Inventory."""
    mask = gzip.decompress((HERE / "six-prefix-mask.bin.gz").read_bytes())
    assert len(mask) == 2**19 and hashlib.sha256(mask).hexdigest() == MASK_HASH
    width = BITS_PER_WORD // 8
    words = [int.from_bytes(mask[i:i + width], "little") for i in range(0, len(mask), width)]
    groups = [words[i:i + WORDS_PER_GROUP] for i in range(0, len(words), WORDS_PER_GROUP)]
    with TemporaryDirectory(prefix="gale-prefix-proof-") as directory:
        work = Path(directory)
        (work / "PrefixMask.lean").write_bytes((HERE / "PrefixMask.lean").read_bytes())
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (directory, env.get("LEAN_PATH"))))

        def compile_module(name, *, memory_limit_mb=2500):
            limit = ["-M", str(memory_limit_mb)] if memory_limit_mb is not None else []
            subprocess.run(["lean", "-j1", *limit, "-o", name + ".olean", name + ".lean"],
                           cwd=work, env=env, check=True)

        version = subprocess.check_output(["lean", "--version"], text=True).strip()
        if "version 4.35.0," not in version:
            raise RuntimeError("Use Lean 4.35.0 for this certificate")
        print(version, flush=True)
        compile_module("PrefixMask")
        modules = []
        for start in range(0, len(groups), GROUPS_PER_MODULE):
            name = f"MaskPart{start // GROUPS_PER_MODULE}"
            modules.append(name)
            declarations = [lean_group(i, groups[i]) for i in range(start, start + GROUPS_PER_MODULE)]
            source = "\n".join(["import PrefixMask", "namespace GaleWitness",
                                "set_option maxRecDepth 100000", "set_option maxHeartbeats 0",
                                *declarations, "end GaleWitness"])
            (work / (name + ".lean")).write_text(source)
            compile_module(name)
            print(f"{name}: verified {GROUPS_PER_MODULE * WORDS_PER_GROUP * BITS_PER_WORD} bits", flush=True)

        ids = range(len(groups))
        appends = " ++ ".join(f"group{i}" for i in ids)
        totals = ", ".join(f"total{i}" for i in ids)
        lengths = ", ".join(f"length{i}" for i in ids)
        imports = "\n".join("import " + name for name in modules)
        proof = f"""{imports}
namespace GaleWitness
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def maskWords : List Nat := {appends}
theorem mask_shape : maskWords.length = 4096 := by
  simp only [maskWords, List.length_append, {lengths}]
theorem marked_width_six : tally 1024 maskWords = 417517 := by
  simp only [maskWords, tally_append, {totals}]
theorem explicit_prefix_inventory :
    (candidatePrefixes maskWords).Nodup ∧
    (candidatePrefixes maskWords).length = 1535997 := by
  exact ⟨candidates_nodup _, by rw [candidates_length, marked_width_six]⟩
theorem first_six_digit_component (i : Nat) (h : i ∈ selectedFrom 1024 0 maskWords) :
    i / 262144 < 16 := by
  have hlt := (selected_bounds h).2
  rw [mask_shape] at hlt
  omega
#print axioms explicit_prefix_inventory
#print axioms first_six_digit_component
end GaleWitness
"""
        (work / "Inventory.lean").write_text(proof)
        compile_module("Inventory")
        if after_inventory is not None:
            after_inventory(work, compile_module)


if __name__ == "__main__":
    build()
