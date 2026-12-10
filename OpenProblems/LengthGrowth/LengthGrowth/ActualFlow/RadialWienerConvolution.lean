import LengthGrowth.ActualFlow.RadialWienerMultiplier

noncomputable section
open Finset
namespace LengthGrowth.RadialWiener

private theorem mark_sum {ι:Type*} [Fintype ι] {k:ℕ} (a:Fin (k+1))
    (p b:ι→ℝ) :
    (∑f:Fin (k+1)→ι,p (f a)*(∏i,b (f i)))=(∑x,p x*b x)*(∑x,b x)^k := by
  classical
  let c:=fun (i:Fin (k+1)) (x:ι)=>if i=a then p x*b x else b x
  have term (f:Fin (k+1)→ι) : p (f a)*(∏i,b (f i))=∏i,c i (f i) := by
    rw [Fin.prod_univ_succAbove (fun i=>b (f i)) a,Fin.prod_univ_succAbove (fun i=>c i (f i)) a]
    simp [c,Fin.succAbove_ne,mul_assoc]
  simp_rw [term]
  rw [←Fintype.prod_sum c,Fin.prod_univ_succAbove _ a]
  simp [c,Fin.succAbove_ne]

/-- The absolute Fourier convolution bound for any monomial, any finite
input spectrum, and arbitrary real input frequencies (including n/m).
All constants are independent of the spectral cut-off and covering number. -/
theorem finite_convolution {ι:Type*} [Fintype ι] {k:ℕ}
    (freq A:ι→ℝ) (positive:∀x,0≤A x)
    (j:Fin (k+1)→ℕ) (ord:∑i,(j i-1)≤3) :
    (∑f:Fin (k+1)→ι,weight (∑i,freq (f i))*(∏i,|freq (f i)|^(j i)*A (f i))) ≤
      ((k+1:ℕ):ℝ)^2*(∑x,weight (freq x)^5*A x)*(∑x,weight (freq x)*A x)^k := by
  classical
  let N:ℝ:=k+1
  let w:=fun x=>weight (freq x)
  let b:=fun x=>w x*A x
  have term (f:Fin (k+1)→ι) : weight (∑i,freq (f i))*(∏i,|freq (f i)|^(j i)*A (f i)) ≤
      N*(∑i,w (f i)^4)*(∏i,b (f i)) := by
    have h:=tuple_bound (Nat.succ_pos k) (fun i=>freq (f i)) j ord
    have h':=mul_le_mul_of_nonneg_right h (Finset.prod_nonneg (s:=univ) (f:=fun i=>A (f i)) (fun i _=>positive _))
    unfold b w N
    simpa only [prod_mul_distrib,Nat.cast_succ,mul_assoc] using h'
  calc
    _ ≤ ∑f:Fin (k+1)→ι,N*(∑i,w (f i)^4)*(∏i,b (f i)):=sum_le_sum (fun f _=>term f)
    _ = N*∑a:Fin (k+1),∑f:Fin (k+1)→ι,w (f a)^4*(∏i,b (f i)) := by
      rw [sum_comm]
      simp only [mul_sum,sum_mul,mul_assoc]
    _ = N*∑_:Fin (k+1),(∑x,w x^4*b x)*(∑x,b x)^k := by
      simp_rw [mark_sum (p:=fun x=>w x^4) (b:=b)]
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,N,Nat.cast_add,Nat.cast_one]
      have eq: (fun x=>w x^4*b x)=(fun x=>weight (freq x)^5*A x):=by funext x;dsimp [w,b];ring
      rw [eq]
      ring

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.finite_convolution
