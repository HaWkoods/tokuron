(* NUM 11: run in a new Mathematica notebook; not kernel-tested. *)
ClearAll[hs,forward,central,ref,rows,good,err];
hs=Table[10.^(-k),{k,1,16}];
forward[h_] := (Sin[1.+h]-Sin[1.])/h;
central[h_] := (Sin[1.+h]-Sin[1.-h])/(2 h);
ref=N[Cos[1],50];
err[v_] := N[Abs[Rationalize[v,0]-ref],20];
rows=Table[{h,err[forward[h]],
 err[central[h]]},{h,hs}];
Print[TableForm[rows]];
good=Table[Select[rows[[All,{1,i}]],Last[#]>0&],
 {i,{2,3}}];
Print[ListLogLogPlot[good,Joined->True,
 PlotLegends->{"forward","central"},
 AxesLabel->{"h","absolute error"}]];
