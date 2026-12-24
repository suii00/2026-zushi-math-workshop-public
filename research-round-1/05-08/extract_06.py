"""Extract the labelled 25,379-letter word from Keränen's published HTML."""
import hashlib
import html
import re
import sys
from pathlib import Path

source, forward, reverse = map(Path,sys.argv[1:])
plain = html.unescape(re.sub('<[^>]+>', '', source.read_text(encoding='latin1')))
match = re.search(r'(?m)^aa2f25379\s*\n([abc]+)', plain)
if not match:
    raise SystemExit('label or word missing')
word = match[1]
data = (word+'\n').encode()
if hashlib.sha256(data).hexdigest()!='7bdc96f0e801ba3686ec3809937dc1639fc5b127e70e54b011cfb8d7b2270aa0':
    raise SystemExit('published seed digest mismatch')
forward.write_bytes(data)
reverse.write_bytes((word[::-1]+'\n').encode())
