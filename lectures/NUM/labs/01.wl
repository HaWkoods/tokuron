(* NUM 01: run in a new Mathematica notebook; not kernel-tested. *)
ClearAll[x, vals, naive, stable, ref];
Print[{1/3, N[1/3], N[1/3, 40]}];
Print[{Precision[0.1], Precision[N[1/10, 40]]}];
Print[N[SetPrecision[0.1, 40] - 1/10, 12]];
x = 10^-16;
naive = Sqrt[1. + N[x]] - 1.;
stable = N[x]/(Sqrt[1. + N[x]] + 1.);
ref = N[x/(Sqrt[1+x]+1), 50];
Print[{naive, stable, ref}];
vals = Table[{k, Sqrt[1.+10.^(-k)]-1.,
  10.^(-k)/(Sqrt[1.+10.^(-k)]+1.)}, {k, 1, 18}];
Print[TableForm[vals]];
