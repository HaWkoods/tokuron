(* NUM 10: run in a new Mathematica notebook; not kernel-tested. *)
ClearAll[f,n,equi,cheb,pe,pc,ip,x,grid,errs];
f[x_] := 1/(1+25 x^2);
n=10;
equi=N[Table[-1+2 j/n,{j,0,n}],40];
cheb=N[Table[Cos[(2 j+1) Pi/(2 n+2)],{j,0,n}],40];
pe=InterpolatingPolynomial[Transpose[{equi,f/@equi}],x];
pc=InterpolatingPolynomial[Transpose[{cheb,f/@cheb}],x];
ip=Interpolation[Transpose[{equi,f/@equi}],
 InterpolationOrder->1];
Print[Plot[{f[x],pe,pc,ip[x]},{x,-1,1},
 PlotRange->All,PlotLegends->{"f","equal","Cheb","linear"}]];
grid=N[Table[-1+2 j/1000,{j,0,1000}],30];
errs=Table[Max[Abs[(f[#]-(p/.x->#))]& /@ grid]],
 {p,{pe,pc}}];
Print[errs];
