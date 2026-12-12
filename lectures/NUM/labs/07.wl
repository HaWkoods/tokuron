(* NUM 07: run in a new Mathematica notebook; not kernel-tested. *)
ClearAll[data,mat,rhs,beta,qn,rn,qrsol,t,pred];
data={{0,1},{1,2},{2,2},{3,4}};
mat=({1,#[[1]]}& /@ data); rhs=data[[All,2]];
beta=LeastSquares[N[mat],N[rhs]];
{qn,rn}=QRDecomposition[N[mat]];
qrsol=LinearSolve[rn,qn.N[rhs]];
Print[{beta,qrsol,LinearSolve[Transpose[mat].mat,
 Transpose[mat].rhs]}];
Print[Transpose[mat].(rhs-mat.beta)];
Print[{Dimensions[qn],Dimensions[rn],
 Norm[ConjugateTranspose[qn].rn-N[mat]]}];
pred[t_] := beta[[1]]+beta[[2]] t;
Print[Show[ListPlot[data,PlotStyle->Red],
 Plot[pred[t],{t,0,3}],PlotRange->All]];
