"""Lossless per-cut delta coding. The original ASCII file is the proof object."""
import argparse
import gzip
from pathlib import Path


def emit_var(out,n):
    while n>=128:
        out.append((n&127)|128);n>>=7
    out.append(n)


def pack(source,target):
    with source.open() as inp, target.open('wb') as raw, gzip.GzipFile(fileobj=raw,mode='wb',mtime=0,compresslevel=6,filename='') as dst:
        line=inp.readline();dst.write(line.encode('ascii'))
        for header in inp:
            vertex,n=map(int,header.split());dst.write(header.encode('ascii'))
            data=bytearray();prev=0
            for _ in range(n):
                code=int(inp.readline(),16)
                if code<=prev:raise ValueError('not increasing')
                emit_var(data,code-prev);prev=code
                if len(data)>65536:dst.write(data);data.clear()
            dst.write(data)


def unpack(source,target):
    with gzip.open(source,'rb') as inp,target.open('w') as out:
        out.write(inp.readline().decode('ascii'))
        while header:=inp.readline():
            vertex,n=map(int,header.split());out.write(f'{vertex} {n}\n')
            prev=0
            for _ in range(n):
                delta=0;shift=0
                while True:
                    part=inp.read(1)
                    if not part:raise ValueError('truncated delta')
                    byte=part[0];delta|=(byte&127)<<shift
                    if byte<128:break
                    shift+=7
                if not delta:raise ValueError('nonpositive delta')
                prev+=delta;out.write(f'{prev:x}\n')


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('command',choices=('pack','unpack'))
    parser.add_argument('source',type=Path);parser.add_argument('target',type=Path)
    args=parser.parse_args()
    (pack if args.command=='pack' else unpack)(args.source,args.target)
