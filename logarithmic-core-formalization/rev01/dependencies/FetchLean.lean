import Cache.Requests
open Cache IO Hashing Requests System in
def main (args : List String) : IO Unit := CacheM.run do
  let roots ← parseArgs args
  let memo ← getHashMemo roots
  let hm ← memo.filterByRootModules roots.keys
  validateLeanTar
  downloadFiles MATHLIBREPO hm false true (warnOnMissing := true)
  unpackCache hm false
