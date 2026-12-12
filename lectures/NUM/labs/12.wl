(* NUM 12: run in a new Mathematica notebook; not kernel-tested. *)
ClearAll[f,trap,simp,ref,rows,ns];
f[x_] := Exp[-x^2];
trap[n_] := Module[{h=1/n},
 N[h (f[0]/2+Sum[f[i h],{i,1,n-1}]+f[1]/2),40]];
simp[n_] := Module[{h=1/n},
 N[h/3 (f[0]+f[1]+4 Sum[f[(2 i-1) h],{i,1,n/2}]
 +2 Sum[f[2 i h],{i,1,n/2-1}]),40]];
ref=N[Sqrt[Pi] Erf[1]/2,50];
ns={4,8,16,32,64};
rows=Table[{1/n,Abs[trap[n]-ref],Abs[simp[n]-ref]},
 {n,ns}];
Print[TableForm[rows]];
Print[ListLogLogPlot[{rows[[All,{1,2}]],
 rows[[All,{1,3}]]},Joined->True,
 PlotLegends->{"trapezoid","Simpson"}]];
Print[NIntegrate[f[x],{x,0,1},WorkingPrecision->50]];

(* Supplement *)
ClearAll[sim1,adapt,f,ans,ref];
sim1[f_,a_,b_] := (b-a)/6 (f[a]+4 f[(a+b)/2]+f[b]);
adapt[f_,a_,b_,tol_,depth_Integer] := Module[
 {m=(a+b)/2,s0,s1,left,right},
 s0=sim1[f,a,b]; s1=sim1[f,a,m]+sim1[f,m,b];
 If[Abs[s1-s0]/15<=tol,Return[s1+(s1-s0)/15]];
 If[depth<=0,Return[$Failed]];
 left=adapt[f,a,m,tol/2,depth-1];
 right=adapt[f,m,b,tol/2,depth-1];
 If[left===$Failed||right===$Failed,$Failed,left+right]];
f[x_] := Exp[-400 (x-3/10)^2];
ans=adapt[f,N[0,40],N[1,40],10^-8,20];
ref=NIntegrate[f[x],{x,0,1},WorkingPrecision->40];
Print[{ans,ref}];
If[ans=!=$Failed,Print[Abs[ans-ref]]];
