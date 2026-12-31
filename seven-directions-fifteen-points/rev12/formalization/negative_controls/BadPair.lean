import FanoNodup
example (s : Fano.Slopes) (h : StrictMono s) : Fano.p00 s ≠ Fano.p00 s :=
  Fano.d00_01 s h
