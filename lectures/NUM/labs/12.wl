(* NUM 12: run in a new Mathematica notebook; not kernel-tested. *)
ClearAll[f,trap,simp,ref,rows,ns];
f[x_] := Exp[-x^2];
trap[n_] := Module[{h=1/n},
 N[h (f[0]/2+Sum[f[i h],{i,1,n-1}]+f[1]/2),40]];
simp[n_] := Module[{h=1/n},
 N[h/3 (f[0]+f[1]+4 Sum[f[(2 i-1) h],{i,1,n/2}]
 +2 Sum[f[2 i h],{i,1,n/2-1}]),40]];
ref=N[Sqrt[Pi] Erf[1]/2,50];
ns={4,8,16,32,64};
rows=Table[{1/n,Abs[trap[n]-ref],Abs[simp[n]-ref]},
 {n,ns}];
Print[TableForm[rows]];
Print[ListLogLogPlot[{rows[[All,{1,2}]],
 rows[[All,{1,3}]]},Joined->True,
 PlotLegends->{"trapezoid","Simpson"}]];
Print[NIntegrate[f[x],{x,0,1},WorkingPrecision->50]];
