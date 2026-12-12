(* NUM 15: run in a new Mathematica notebook; not kernel-tested. *)
ClearAll[heat,grid,mat,rhs,v,rows,pts,sol,x,u];
heat[n_Integer] := Module[{h=1/n,grid,mat,rhs,v},
 grid=N[Range[n-1] h,40];
 mat=SparseArray[{Band[{1,1}]->2,
  Band[{1,2}]->-1,Band[{2,1}]->-1},{n-1,n-1}]/h^2;
 rhs=N[Pi^2 Sin[Pi grid],40];
 v=LinearSolve[N[mat,40],rhs];
 {Transpose[{N[Range[0,n] h,40],Join[{0},v,{0}]}],
  Norm[mat.v-rhs,Infinity]}];
rows=Table[Module[{ans=heat[n],p,err},
 p=ans[[1]];
 err=Max[Abs[p[[All,2]]-Sin[Pi p[[All,1]]]]];
 {n,err,N[Pi^4/(96 n^2)],ans[[2]]}],
 {n,{10,20,40,80,160}}];
Print[TableForm[rows]];
pts=heat[20][[1]];
Print[Show[Plot[Sin[Pi x],{x,0,1}],
 ListLinePlot[pts,PlotStyle->Red]]];
sol=NDSolveValue[{-u''[x]==Pi^2 Sin[Pi x],
 u[0]==0,u[1]==0},u,{x,0,1}];
Print[{sol[1/2],1}];
