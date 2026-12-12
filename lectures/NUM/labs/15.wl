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

(* Supplement *)
ClearAll[thomas,n,h,rhs,mat,x1,x2,grid,t1,t2];
thomas[a_,b_,c_,d_] := Catch[Module[
 {p=b,r=d,x,m=Length[b],i,q},
 Do[If[p[[i-1]]==0,Throw[$Failed]];
  q=a[[i-1]]/p[[i-1]];
  p[[i]]=p[[i]]-q c[[i-1]];
  r[[i]]=r[[i]]-q r[[i-1]],{i,2,m}];
 If[p[[m]]==0,Throw[$Failed]];
 x=ConstantArray[0,m]; x[[m]]=r[[m]]/p[[m]];
 Do[x[[i]]=(r[[i]]-c[[i]] x[[i+1]])/p[[i]],
 {i,m-1,1,-1}];x]];
n=1000; h=1./n; grid=Range[n-1] h;
rhs=h^2 Pi^2 Sin[Pi grid];
mat=SparseArray[{Band[{1,1}]->2.,
 Band[{1,2}]->-1.,Band[{2,1}]->-1.},{n-1,n-1}];
{t1,x1}=AbsoluteTiming[thomas[ConstantArray[-1.,n-2],
 ConstantArray[2.,n-1],ConstantArray[-1.,n-2],rhs]];
{t2,x2}=AbsoluteTiming[LinearSolve[mat,rhs]];
Print[{t1,t2,Norm[x1-x2,Infinity]}];
Print[{Norm[mat.x1-rhs,Infinity],
 Norm[x1-Sin[Pi grid],Infinity]}];
