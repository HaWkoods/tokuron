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

(* Review supplement *)
ClearAll[kep,dkep,safe,ans,z];
kep[z_] := z-(4/5) Sin[z]-1;
dkep[z_] := 1-(4/5) Cos[z];
safe[f_,df_,a_,b_,n_Integer] := Module[
 {lo=a,hi=b,m,c,v,j},
 If[Sign[f[lo]] Sign[f[hi]]>=0,Return[$Failed]];
 Do[m=(lo+hi)/2;c=m;
  If[df[m]!=0,v=m-f[m]/df[m];
   If[lo+(hi-lo)/4<=v<=hi-(hi-lo)/4,c=v]];
  If[f[c]==0,lo=c;hi=c;Break[]];
  If[Sign[f[c]]==Sign[f[lo]],lo=c,hi=c],
 {j,n}];{lo,hi}];
ans=safe[kep,dkep,N[0,50],N[Pi,50],90];
Print[N[{Mean[ans],(Last[ans]-First[ans])/2,
 5 Abs[kep[Mean[ans]]]},20]];
Print[FindRoot[kep[z]==0,{z,N[1,50]},
 WorkingPrecision->50]];
