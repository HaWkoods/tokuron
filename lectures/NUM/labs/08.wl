(* NUM 08: run in a new Mathematica notebook; not kernel-tested. *)
ClearAll[mat,step,ray,seq,rows,invstep,vec];
mat={{2.,-1.},{-1.,2.}};
step[v_] := Normalize[mat.v];
ray[v_] := (v.mat.v)/(v.v);
seq=NestList[step,Normalize[{2.,1.}],14];
rows=Table[{k,ray[seq[[k+1]]],
 Norm[mat.seq[[k+1]]-ray[seq[[k+1]]] seq[[k+1]]]},
 {k,0,14}];
Print[TableForm[rows]];
Print[Eigenvalues[mat]];
Print[ListLogPlot[rows[[All,{1,3}]],Joined->True]];
invstep[v_] := Normalize[
 LinearSolve[mat-0.8 IdentityMatrix[2],v]];
vec=Last[NestList[invstep,Normalize[{2.,1.}],10]];
Print[{vec,ray[vec]}];
