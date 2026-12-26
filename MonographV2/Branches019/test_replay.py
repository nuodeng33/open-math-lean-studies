"""Inputs and rejection tests for the three exceptional hyperplanes."""
import replay as b


def check_one(repo, tag):
    j,plan,case,files = b.load(repo,tag)
    stem = 'NW019'+tag.capitalize()
    header = files[stem+'.Prepare'].decode()
    end = files[stem+'.Final'].decode()
    m = stem+'.Block0000'
    src = files[m]
    count = len(b.pairs(m,src)[1])
    assert count>2
    done = 0

    def reject(fn):
        nonlocal done
        try:
            fn()
        except (KeyError, ValueError):
            done += 1
            return
        raise ValueError("invalid branch accepted")

    args = (j,repo,tag)
    for other in b.CHOICES:
        if other != tag:
            reject(lambda:b.compare(j,repo,other,header,end))
    local = b.re.search(r"^def orig : List ℕ := \[(.*)\]$",header,b.re.M)
    vals = local[1].split(", ")
    assert len(vals)==12
    for i in range(12):
        change = list(vals)
        change[i] = hex(int(vals[i],16)^1)
        reject(lambda:b.compare(*args,header.replace(local[1],", ".join(change)),end))
    reject(lambda:b.compare(*args,header.replace("31,10,2502,orig","31,9,2502,orig"),end))
    reject(lambda:b.compare(*args,header,end.replace("orig.take 11","orig.take 10")))
    reject(lambda:b.compare(*args,header,end.replace("2502 10008 orig","2502 10004 orig")))
    reject(lambda:b.compare(*args,header,end.replace("(hx :", "(wrong :")))
    for ends in ([count-1],[],[1,1,count],[0,count],[count,count+1],[count+1]):
        reject(lambda:list(b.expand(m,src,ends)))
    reject(lambda:list(b.expand(m,src.replace(b'lemma ',b'def ',1),[count])))
    reject(lambda:list(b.expand(case["endpoint_module"],files[case["endpoint_module"]],[1])))
    reject(lambda:j.check_kernel("replaying "+m+"\n",list(files)))
    assert done==27
    print("Checked",tag,len(files),"modules and",done,"rejections")


if __name__=='__main__':
    if not __debug__:
        raise ValueError("run without optimization")
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo",type=b.Path,default=b.ROOT.parent.parent)
    opt=p.parse_args()
    for tag in b.CHOICES:
        check_one(opt.repo.resolve(),tag)
