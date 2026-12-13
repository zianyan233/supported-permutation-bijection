"""Sanity checks on the Lean replay transcript and the project sources."""
import pathlib,re,sys
root=pathlib.Path(__file__).resolve().parents[1]
transcript=pathlib.Path(sys.argv[1]) if len(sys.argv)>1 else root/'verification'/'axioms.txt'
markers={}
for line in transcript.read_text().splitlines():
    match=re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",line)
    if not match:raise RuntimeError(line)
    name,raw=match.groups()
    if name in markers or not name.startswith('SupportedSwap.'):raise RuntimeError(name)
    axioms=set(raw.split(', ')) if raw else set()
    if not axioms<={'propext','Classical.choice','Quot.sound'}:raise RuntimeError((name,axioms))
    markers[name]=axioms
if len(markers)!=69 or 'SupportedSwap.Mark.problem524' not in markers:raise RuntimeError('missing theorem')
sources=sorted((root/'lean').glob('*.lean'))
if len(sources)!=16:raise RuntimeError('incomplete source list')
for source in sources:
    if re.search(r'\b(sorryAx|sorry|admit|axiom|native_decide|unsafe)\b',source.read_text()):
        raise RuntimeError(source.name)
print('PASS: 16 source modules, 69 standard-only axiom reports including SupportedSwap.Mark.problem524.')
