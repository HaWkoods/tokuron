(* NUM 09: run in a new Mathematica notebook; not kernel-tested. *)
ClearAll[lag,data,poly,x,grid,err];
lag[data_,z_] := Total[Table[data[[i,2]]
 Times@@Table[If[j==i,1,(z-data[[j,1]])/
 (data[[i,1]]-data[[j,1]])],{j,Length[data]}],
 {i,Length[data]}]];
data={{0,1},{1,3},{2,2}};
poly=Expand[lag[data,x]];
Print[{poly,poly/.x->3/2}];
Print[InterpolatingPolynomial[data,x]//Expand];
data={{0,1},{1,E}};
poly=lag[data,x];
grid=Table[k/100,{k,0,100}];
err=N[Abs[(Exp[#]-(poly/.x->#))]& /@ grid];
Print[{Max[err],N[E/8]}];
Print[Plot[{Exp[x],poly},{x,0,1},
 PlotLegends->{"f","interpolant"}]];
