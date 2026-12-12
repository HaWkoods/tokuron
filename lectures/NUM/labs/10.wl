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
errs=Table[Max[Abs[(f[#]-(p/.x->#))]& /@ grid],
 {p,{pe,pc}}];
Print[errs];

(* Review supplement *)
ClearAll[weights,bary,xx,yy,ww,grid,values];
weights[xx_] := Table[1/(Times@@Table[
 If[j==i,1,xx[[i]]-xx[[j]]],{j,Length[xx]}]),
 {i,Length[xx]}];
bary[xx_,yy_,ww_,z_] := Module[{j,d,q},
 j=FirstPosition[xx,t_/;TrueQ[t==z],Missing[]];
 If[!MissingQ[j],Return[yy[[First[j]]]]];
 d=z-xx;q=ww/d;(q.yy)/Total[q]];
xx=N[Table[Cos[(2 j+1) Pi/22],{j,0,10}],50];
yy=1/(1+25 xx^2);ww=weights[xx];
grid=N[Range[-100,100]/100,40];
values=bary[xx,yy,ww,#]& /@ grid;
Print[Max[Abs[MapThread[bary[xx,yy,ww,#1]-#2&,
 {xx,yy}]]]];
Print[ListLinePlot[Transpose[{grid,values}]]];
