"""Check the offline publication record against the repository and optionally a download folder."""
import argparse
import hashlib
import io
import json
import re
import zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
TOP = ROOT.parent


def verify(ok, label):
    if not ok:
        raise SystemExit('Failed check for ' + label)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def record(name):
    return json.loads((HERE / (name + '.json')).read_bytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--downloads', type=Path,
                        help='Directory containing the PDF, TeX and ZIP from the version DOI')
    args = parser.parse_args()
    version = record('zenodo')
    issue = record('issue')
    work = record('orcid')
    gh = record('github')
    doi = version['doi']
    title = version['title']
    verify(doi.startswith('10.5281/zenodo.') and version['datacite']=='findable', 'DOI')
    verify(version['type']=='Preprint' and version['version']=='v1' and version['license']=='CC BY 4.0', 'version')
    verify(len(gh['files'])>=8 and gh['proof']=='71d9ca6c50c3b569a5bc4cbd758f8e2845fc023c', 'pinned proof')
    verify(version['source'].endswith('/9e373dbd5c6b44b3d4686c328edf38ee426fd5c4/FixedXC'), 'pinned article')
    verify(issue['url'].startswith('https://github.com/google-deepmind/formal-conjectures/issues/12315#issuecomment-'), 'comment')
    verify(version['source'] == gh['source'], 'GitHub revision')
    verify(version['creator'] == 'Minrui Xu' and version['orcid'] == work['orcid'], 'creator')
    verify(doi in work['work']['doi'] and title == work['work']['title'], 'ORCID title and DOI')
    verify(work['work']['visibility'].lower() == 'public' and
           work['work']['kind'].lower() == 'preprint', 'ORCID publication type')
    verify(doi in issue['body'] and title in issue['body'], 'upstream issue')
    for item in (issue['body'], version['descriptions'][0]['description']):
        verify(all(q in item for q in ('OpenAI', '10.5281/zenodo.25578336')), 'disclosures')
    files = {e['name']: e['sha256'] for e in version['files']}
    verify(set(files)=={'fixed-dimension.pdf','fixed-dimension.tex','FixedXC-source-v1.zip'}, 'three release files')
    saved = {line[66:]: line[:64] for line in (HERE / 'SHA256SUMS').read_text().splitlines()}
    verify(saved == files, 'release digests')
    docs = (HERE / 'README.md').read_text(encoding='utf8')
    verify(all(s in docs for s in [doi, title, issue['url'], *files, *files.values()]), 'links')
    for name, digest in files.items():
        if name.endswith(('.pdf', '.tex')):
            v = (ROOT / 'Paper' / name).read_bytes()
            verify(sha(v) == digest, name)
        if args.downloads is not None:
            v = (args.downloads / name).read_bytes()
            verify(sha(v) == digest, name + ' download')
            if name.endswith('.zip'):
                verify_archive(v)
    for file in (ROOT / 'Verification' / 'sources.sha256').read_text().splitlines():
        path = (ROOT / file[66:]).resolve()
        verify(path.is_relative_to(TOP) and sha(path.read_bytes()) == file[:64], path.name)
    log = (ROOT / 'Verification' / 'verify.log').read_text(encoding='utf8')
    count = int(re.search(r'PASS (\d+) modules', log)[1])
    entries = re.findall(r'^\[\d+/\d+\] (\S+) ([a-f0-9]{64})$', log, re.M)
    verify(count == len(entries) and 'with --fresh' in log and
           'Replay complete. Local object hashes unchanged.' in log, 'replay')
    for mod, digest in entries:
        project = TOP / mod.split('.')[0]
        source = project / 'Lean' / (mod.replace('.', '/') + '.lean')
        verify(sha(source.read_bytes()) == digest, mod)
    print('Verified', doi, 'with', count, 'local modules and', len(files), 'release file records.')


def verify_archive(data):
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        verify(z.testzip() is None, 'source archive CRC')
        names = set(z.namelist())
        verify(len(names) == len(z.namelist()), 'distinct filenames')
        seen = set()
        for line in z.read('SHA256SUMS').decode().splitlines():
            file = line[66:]
            content = z.read(file)
            verify(sha(content) == line[:64], file)
            seen.add(file)
            if file.startswith((ROOT.name + '/Lean/', ROOT.name + '/Verification/',
                                ROOT.name + '/Paper/', 'PolygonXC/Lean/',
                                'StructureCompetition/Lean/')):
                p = (TOP / file).resolve()
                verify(p.is_relative_to(TOP) and p.read_bytes() == content, file)
        verify(names == seen | {'SHA256SUMS'}, 'source archive coverage')


if __name__ == '__main__':
    main()
