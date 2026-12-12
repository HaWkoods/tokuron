(* NUM 14: run in a new Mathematica notebook; not kernel-tested. *)
ClearAll[r1,r2,r4,rows,pts,hs,rr];
r1[z_] := 1+z;
r2[z_] := 1+z+z^2/2;
r4[z_] := 1+z+z^2/2+z^3/6+z^4/24;
hs={1/10,1/20,1/40,1/80,1/160};
rows=Table[{h,Sequence@@Table[
 Abs[N[rr[-2 h]^(1/h)-Exp[-2],40]],
 {rr,{r1,r2,r4}}]}, {h,hs}];
Print[TableForm[rows]];
Print[ListLogLogPlot[Table[rows[[All,{1,i}]],
 {i,2,4}],Joined->True,
 PlotLegends->{"Euler","midpoint","RK4"}]];
Print[RegionPlot[Abs[r4[x+I y]]<1,
 {x,-4,1},{y,-4,4},AxesLabel->{"Re z","Im z"}]];
pts=Table[{0.03 k,(-2.)^k,(1/4.)^k,Exp[-3. k]},
 {k,0,12}];
Print[ListLinePlot[Table[pts[[All,{1,i}]],{i,2,4}],
 PlotLegends->{"explicit","implicit","exact"}]];
