(* NUM 13: run in a new Mathematica notebook; not kernel-tested. *)
ClearAll[euler,f,exact,pts,rows,sol,t,temp];
euler[f_,{a_,b_},y0_,n_Integer] :=
 Module[{h=(b-a)/n,y=N[y0],j,ans},
 ans=ConstantArray[0,n+1]; ans[[1]]=y;
 Do[y=y+h f[a+j h,y]; ans[[j+2]]=y,{j,0,n-1}];
 Transpose[{Table[a+j h,{j,0,n}],ans}]];
f[t_,y_] := -(y-20)/10;
exact[t_] := 20+60 Exp[-t/10];
pts=euler[f,{0,20},80,20];
Print[Show[Plot[exact[t],{t,0,20}],
 ListLinePlot[pts,PlotStyle->Red]]];
rows=Table[{20/n,Abs[Last[euler[f,{0,20},80,n]][[2]]
 -N[exact[20]]]}, {n,{10,20,40,80,160}}];
Print[TableForm[rows]];
sol=NDSolveValue[{temp'[t]==-(temp[t]-20)/10,
 temp[0]==80},temp,{t,0,20}];
Print[{sol[20],N[exact[20]]}];
