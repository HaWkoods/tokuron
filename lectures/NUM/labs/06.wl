(* NUM 06: run in a new Mathematica notebook; not kernel-tested. *)
ClearAll[mat,rhs,jac,gs,js,ss,errors,xtrue];
mat={{4.,-1.,0.},{-1.,4.,-1.},{0.,-1.,4.}};
rhs={3.,2.,3.}; xtrue=LinearSolve[mat,rhs];
jac[x_] := x+(rhs-mat.x)/Diagonal[mat];
gs[x_] := Module[{z=x,i},
 Do[z[[i]]=z[[i]]+(rhs[[i]]-mat[[i]].z)/mat[[i,i]],
 {i,Length[x]}];z];
js=NestList[jac,{0.,0.,0.},20];
ss=NestList[gs,{0.,0.,0.},20];
errors[seq_] := Map[Norm[#-xtrue,Infinity]&,seq];
Print[{Last[js],Last[ss],xtrue}];
Print[ListLogPlot[{errors[js],errors[ss]},
 Joined->True,PlotLegends->{"Jacobi","GS"},
 AxesLabel->{"iteration","error"}]];
