(* NUM 05: run in a new Mathematica notebook; not kernel-tested. *)
ClearAll[elim,mat,rhs,sol,eps];
elim[a_,b_,pivot_:True] := Catch[Module[
 {m=Join[a,Transpose[{b}],2],n=Length[b],k,i,j,r,x},
 For[k=1,k<=n,k++,
  r=If[pivot,k-1+First[Ordering[Abs[m[[k;;n,k]]],-1]],k];
  If[r!=k,m[[{k,r}]]=m[[{r,k}]]];
  If[m[[k,k]]==0,Throw[$Failed]];
  For[i=k+1,i<=n,i++,
   m[[i]]=m[[i]]-m[[i,k]]/m[[k,k]] m[[k]]]];
 x=ConstantArray[0,n];
 For[i=n,i>=1,i--,
  x[[i]]=(m[[i,n+1]]-Total[Table[m[[i,j]] x[[j]],{j,i+1,n}]])
    /m[[i,i]]];
 x]];
eps=10^-16;
mat=N[{{eps,1},{1,1}}]; rhs={1.,2.};
Print[elim[mat,rhs,False]];
sol=elim[mat,rhs,True];
Print[{sol,LinearSolve[mat,rhs],Norm[mat.sol-rhs]}];

(* Supplement *)
ClearAll[mat, rhsList, times, solver, vals1, vals2, n];
SeedRandom[123];
n=200;
mat=N[RandomReal[{-1,1},{n,n}]+n IdentityMatrix[n]];
rhsList=RandomReal[{-1,1},{50,n}];
times={AbsoluteTiming[
   vals1=(LinearSolve[mat,#]& /@ rhsList);][[1]],
 AbsoluteTiming[solver=LinearSolve[mat];
   vals2=(solver /@ rhsList);][[1]]};
Print[times];
Print[Max[Norm /@ (vals1-vals2)]];
Print[Max[MapThread[Norm[mat.#1-#2]&,{vals2,rhsList}]]];
