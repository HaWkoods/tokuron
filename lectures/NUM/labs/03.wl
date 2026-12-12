(* NUM 03: run in a new Mathematica notebook; not kernel-tested. *)
ClearAll[f, bisect, g, seq, bracket, niter];
f[x_] := x^3+x-1;
bisect[f_, a_, b_, n_Integer] := Module[{lo=a, hi=b,m,j},
  If[f[lo] f[hi]>=0, Return[$Failed]];
  Do[m=(lo+hi)/2;
    If[f[m]==0, lo=m;hi=m;Break[]];
    If[Sign[f[m]]==Sign[f[lo]], lo=m, hi=m],
    {j,n}];
  {lo,hi}
];
bracket = bisect[f,0,1,26];
Print[N[{bracket, Mean[bracket]},12]];
Print[N[Subtract@@Reverse[bracket]]/2];
g[x_] := Cos[x];
seq = NestList[g, N[1/2,50], 35];
Print[N[Last[seq],15]];
Print[Abs[seq[[-1]]-seq[[-2]]]/(1-Sin[1]) Sin[1]//N];
Print[ListLinePlot[seq, PlotRange->All]];
