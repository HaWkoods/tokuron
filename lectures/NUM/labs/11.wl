(* NUM 11: run in a new Mathematica notebook; not kernel-tested. *)
ClearAll[hs,forward,central,ref,rows,good];
hs=Table[10.^(-k),{k,1,16}];
forward[h_] := (Sin[1.+h]-Sin[1.])/h;
central[h_] := (Sin[1.+h]-Sin[1.-h])/(2 h);
ref=N[Cos[1],50];
rows=Table[{h,Abs[forward[h]-ref],
 Abs[central[h]-ref]},{h,hs}];
Print[TableForm[rows]];
good=Table[Select[rows[[All,{1,i}]],Last[#]>0&],
 {i,{2,3}}];
Print[ListLogLogPlot[good,Joined->True,
 PlotLegends->{"forward","central"},
 AxesLabel->{"h","absolute error"}]];
