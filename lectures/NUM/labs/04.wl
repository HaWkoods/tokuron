(* NUM 04: run in a new Mathematica notebook; not kernel-tested. *)
ClearAll[f, newton, seq, root, vv, ff, jj, step, xx, yy];
f[x_] := x^2-2;
newton[x_] := x-f[x]/(2 x);
seq = NestList[newton, N[1,60], 7];
root = N[Sqrt[2],60];
Print[TableForm[Table[{n, N[seq[[n+1]],15],
  Abs[seq[[n+1]]-root]}, {n,0,7}]]];
Print[FindRoot[f[xx]==0,{xx,N[1,40]},
  WorkingPrecision->40]];
ff = {xx^2+yy^2-1,xx-yy};
jj = Table[D[ff[[i]],v],{i,2},{v,{xx,yy}}];
step[z_] := Module[{rules=Thread[{xx,yy}->z]},
  z+LinearSolve[jj/.rules,-(ff/.rules)]];
vv = NestList[step,N[{4/5,3/5},40],5];
Print[N[vv,12]];
Print[ff/.Thread[{xx,yy}->Last[vv]]];
