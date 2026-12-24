"""Generate and kernel-check the 137116-state proof with resumable, content-checked builds."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import time

from large_certificate import generate
from large_witnesses import generate as generate_witnesses


HERE = Path(__file__).resolve().parent
BASICS = ['PassGame','PassCertificate','PassWords','LargeWords','LargeRanking','LargeChecks']
SOURCE = BASICS + ['LargeBound']
DATA_PARTS = [f'LargeData{i:04}' for i in range(0,1024,16)]
WITNESS_PARTS = [f'LargeWitnessData{i:06}' for i in range(0,137116,4096)]
GAME_CHECKS = [f'LargeGame{i:04}' for i in range(0,1024,4)]
WITNESS_CHECKS = [f'LargeWitnessCheck{i:06}' for i in range(0,137116,256)]
GENERATED = DATA_PARTS + WITNESS_PARTS + GAME_CHECKS + WITNESS_CHECKS + [
    'LargeData','LargeFamily','LargeBox','LargeAllWitnesses'
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path, help='persistent build directory outside the repository')
    parser.add_argument('--certificate-directory',type=Path,
                        help='compile the archived, already generated .lean sources verbatim')
    parser.add_argument('--jobs', type=int, default=3)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('jobs must be positive')
    directory = args.directory.resolve()
    directory.mkdir(parents=True,exist_ok=True)
    version = subprocess.check_output(['lean','--version'],text=True).strip()
    if 'version 4.35.0,' not in version:
        parser.error('use Lean 4.35.0 and mathlib v4.35.0')
    print(version,flush=True)
    env = os.environ.copy()
    paths = [str(Path(p).resolve()) for p in env.get('LEAN_PATH','').split(os.pathsep) if p]
    card_module = next((Path(p)/'Mathlib/Data/Fintype/Card.olean' for p in paths
                        if (Path(p)/'Mathlib/Data/Fintype/Card.olean').is_file()),None)
    if card_module is None:
        parser.error('run this command under lake env in the built Mathlib v4.35.0 checkout')
    env['LEAN_PATH'] = os.pathsep.join([str(directory)] + paths)
    # A change in the generator, Lean version, or any static theorem invalidates
    # all persisted checks. Each completed file also has a SHA-256 receipt.
    stamp = hashlib.sha256(version.encode())
    stamp.update(card_module.read_bytes())
    for source in SOURCE + ['make_certificate','large_certificate','large_witnesses','large_checks']:
        path = HERE/(source + ('.lean' if source in SOURCE else '.py'))
        stamp.update(path.read_bytes())
    for name in SOURCE:
        shutil.copyfile(HERE/(name+'.lean'),directory/(name+'.lean'))
    if args.certificate_directory:
        for name in GENERATED:
            src = args.certificate_directory/(name+'.lean')
            stamp.update(src.read_bytes())
            shutil.copyfile(src,directory/src.name)
    else:
        table = generate(directory)
        generate_witnesses(directory,table)
        del table
    version_id = stamp.hexdigest()

    def compile_module(name):
        src = directory/(name+'.lean')
        target = directory/(name+'.olean')
        receipt_file = directory/(name+'.pass-proof-receipt')
        def digest(path):
            return hashlib.sha256(path.read_bytes()).hexdigest()
        source_id = version_id+' '+digest(src)
        if receipt_file.exists() and target.exists():
            if receipt_file.read_text().strip() == source_id+' '+digest(target):
                return f'cached {name}'
        command=['lean','-j1','-o',target.name,src.name]
        started=time.monotonic()
        result=subprocess.run(command,cwd=directory,env=env,text=True,capture_output=True)
        output=result.stdout+result.stderr
        if result.returncode or 'sorry' in output:
            raise RuntimeError(f'{" ".join(command)} exit {result.returncode}\n{output}')
        receipt_file.write_text(source_id+' '+digest(target)+'\n')
        return f'$ {" ".join(command)}\n{output}exit 0  ({time.monotonic()-started:.1f}s)'

    def batch(modules):
        with ThreadPoolExecutor(args.jobs) as executor:
            pending=[executor.submit(compile_module,m) for m in modules]
            for task in as_completed(pending):
                print(task.result(),flush=True)

    for name in BASICS:
        print(compile_module(name),flush=True)
    batch(DATA_PARTS+WITNESS_PARTS)
    batch(['LargeData','LargeFamily'])
    batch(GAME_CHECKS+WITNESS_CHECKS)
    batch(['LargeBox','LargeAllWitnesses'])
    print(compile_module('LargeBound'),flush=True)
    print(f'Verified {len(GAME_CHECKS)} game modules and {len(WITNESS_CHECKS)} witness modules.',flush=True)


if __name__ == '__main__':
    main()
