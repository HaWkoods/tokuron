(* NUM 02: run in a new Mathematica notebook; not kernel-tested. *)
ClearAll[mat, rhs, xtrue, xhat, res, kappa, eps];
eps = 10^-6;
mat = {{1,1},{1,1+eps}};
xtrue = {1,1}; xhat = {2,0};
rhs = mat.xtrue;
res = rhs-mat.xhat;
kappa = Norm[mat, Infinity] Norm[Inverse[mat], Infinity];
Print[N[{kappa, Norm[res,Infinity],
  Norm[xhat-xtrue,Infinity],
  kappa Norm[res,Infinity]/Norm[rhs,Infinity]}]];
Print[Table[{k, N[Norm[{{1,1},{1,1+10^-k}},Infinity]
  Norm[Inverse[{{1,1},{1,1+10^-k}}],Infinity]]},
  {k,1,12}]//TableForm];
