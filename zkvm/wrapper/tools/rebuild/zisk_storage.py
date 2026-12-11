#!/usr/bin/env python3
"""Account for CPU constant-tree disk bytes from pinned ProofMan metadata.

Matches MerkleTreeGL::getNumNodes/writeFile at 8db05c95. No header is written:
the file concatenates extended constant rows and four-field digest nodes.
This is exact for each listed GL tree, not a total build peak-memory bound.
"""
import argparse
import json
from pathlib import Path


def nodes_words(height, arity):
    count=height
    level=height
    while level>1:
        count+=(-level)%arity
        level=(level+arity-1)//arity
        count+=level
    return count*4


def cpu_map_without_expression_temporaries(info, threads=2):
    """Pinned CPU StarkInfo::setMapOffsets, before setMemoryExpressions."""
    s=info['starkStruct']; n=1<<s['nBits']; e=1<<s['nBitsExt']
    cols=info['mapSectionsN']; nodes=nodes_words(e,s['merkleTreeArity'])
    cm1base=e*cols['cm1']+nodes
    cm2base=max(cm1base+e*cols['cm2']+nodes,cm1base+n*cols['cm1'])
    f=max(cm2base+e*cols['cm3']+nodes+len(info['evMap'])*threads*3,
          cm2base+n*cols['cm2'])
    total=f+3*e
    candidates=[total, f+2*min(len(info['openingPoints']),4)*n*3,
                cm2base+n*cols['cm2']+e*cols['cm2'],
                cm1base+n*cols['cm1']+e*cols['cm1'],
                f+3*e+e*cols['cm3']]
    total+=3*e
    steps=s['steps']
    for i in range(len(steps)-1):
        height=1<<steps[i+1]['nBits']
        total+=(1<<steps[i]['nBits'])*3+nodes_words(height,s['merkleTreeArity'])
    return max(total,*candidates)*8


def tree_bytes(info):
    structure = info['starkStruct']
    if structure['verificationHashType'] != 'GL':
        raise ValueError('only Goldilocks constant trees are supported')
    height = 1 << structure['nBitsExt']
    count = height
    level = height
    arity = structure['merkleTreeArity']
    if arity < 2: raise ValueError('invalid tree arity')
    while level > 1:
        count += (-level) % arity
        level = (level + arity - 1) // arity
        count += level
    source = 8 * height * info['nConstants']
    nodes = count * 4 * 8
    constants = 8 * (1 << structure['nBits']) * info['nConstants']
    first_columns=info['mapSectionsN']['cm1']
    # CPU setMapOffsets reserves the extended stage1, its Merkle nodes,
    # the base stage1 and another extended-stage1 FFT workspace concurrently.
    stage1_min=8*first_columns*(2*height+(1<<structure['nBits']))+nodes
    return {'constant_bytes':constants, 'tree_bytes':source+nodes,
            'extended_constant_bytes':source, 'tree_node_bytes':nodes,
            'cpu_aux_stage1_min_bytes':stage1_min,
            'cpu_aux_geometry_bytes_before_expression_temporaries':cpu_map_without_expression_temporaries(info),
            'base_witness_trace_bytes':8*first_columns*(1<<structure['nBits']),
            'n_bits':structure['nBits'], 'n_bits_ext':structure['nBitsExt'],
            'n_constants':info['nConstants'], 'arity':arity}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--members', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    records = []
    for path in sorted(args.directory.rglob('*.starkinfo.json')):
        records.append({'path':str(path.relative_to(args.directory)), **tree_bytes(json.loads(path.read_text(encoding='utf-8')))})
    archive_bytes = None
    if args.members:
        members=[json.loads(line) for line in args.members.read_text(encoding='utf-8').splitlines()]
        archive_bytes=sum(record['bytes'] for record in members if record['type']=='0')
        # Pinned common/src/setup.rs: Recursive1 borrows its airgroup's
        # Recursive2 starkinfo, but has a distinct constant polynomial/tree.
        for member in members:
            if member['type']!='0' or not member['name'].endswith('/recursive1/recursive1.const'): continue
            parts=Path(member['name']).parts
            split=parts.index('airs')
            shared=Path(*parts[:split])/'recursive2'/'recursive2.starkinfo.json'
            projected=tree_bytes(json.loads((args.directory/shared).read_text(encoding='utf-8')))
            if projected['constant_bytes']!=member['bytes']:
                raise ValueError(f'Recursive1 constants do not match borrowed geometry: {member}')
            records.append({'path':member['name'].removesuffix('.const')+'.consttree',
                            'borrowed_starkinfo':str(shared), **projected})
    total_trees = sum(r['tree_bytes'] for r in records)
    result = {'schema':'proofman-gl-constant-tree-storage-v1', 'tree_count':len(records),
              'constant_tree_bytes':total_trees, 'constant_polynomial_bytes':sum(r['constant_bytes'] for r in records),
              'listed_archive_file_bytes':archive_bytes,
              'archive_plus_cpu_trees_bytes':None if archive_bytes is None else archive_bytes+total_trees,
              'max_cpu_aux_stage1_min_bytes':max((r['cpu_aux_stage1_min_bytes'] for r in records),default=0),
              'max_base_witness_trace_bytes':max((r['base_witness_trace_bytes'] for r in records),default=0),
              'max_cpu_aux_geometry_bytes_before_expression_temporaries':max((r['cpu_aux_geometry_bytes_before_expression_temporaries'] for r in records),default=0),
              'largest_trees':sorted(records,key=lambda r:r['tree_bytes'],reverse=True)[:10],
              'trees':records, 'not_included':['compiler outputs outside archive','program cache','guest/native/Rust builds','proof working memory','pagefile/swap'],
              'source':'https://github.com/0xPolygonHermez/pil2-proofman/blob/8db05c95d94d40ddb08547afc6b96d36a541a869/pil2-stark/src/starkpil/merkleTree/merkleTreeGL.cpp'}
    encoded=json.dumps(result,indent=2)+'\n'
    if args.output: args.output.write_text(encoded,encoding='utf-8')
    print(json.dumps({k:v for k,v in result.items() if k not in ['trees','largest_trees']},indent=2))
    for item in result['largest_trees'][:3]: print(json.dumps(item))


if __name__=='__main__': main()
