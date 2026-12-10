import LengthGrowth.ActualFlow.RadialWienerConvolution
import Mathlib.Analysis.Normed.Ring.InfiniteSum

noncomputable section
open Finset
namespace LengthGrowth.RadialWiener

private theorem tuple_hasSum {ι:Type*} (k:ℕ) (b:Fin k→ι→ℝ)
    (pos:∀i x,0≤b i x) (summable:∀i,Summable (b i)) :
    HasSum (fun f:Fin k→ι=>∏i,b i (f i)) (∏i,∑'x,b i x) := by
  classical
  induction k with
  | zero =>
    simp
  | succ k ih =>
    let B:=fun f:Fin k→ι=>∏i,b i.succ (f i)
    have tail:=ih (fun i=>b i.succ) (fun i=>pos i.succ) (fun i=>summable i.succ)
    have tb:Summable B:=tail.summable
    have all:Summable (fun z:ι×(Fin k→ι)=>b 0 z.1*B z.2):=
      (summable 0).mul_of_nonneg tb (pos 0) (fun f=>prod_nonneg (fun i _=>pos i.succ _))
    rw [Fin.prod_univ_succ]
    apply (Fin.consEquiv (fun _:Fin (k+1)=>ι)).hasSum_iff.mp
    have h:=all.hasSum
    rw [←(summable 0).tsum_mul_tsum tb all,show (∑'f,B f)=_ from tail.tsum_eq] at h
    simpa only [Function.comp_def,Fin.prod_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ] using h

private theorem marked_hasSum {ι:Type*} {k:ℕ} (a:Fin (k+1)) (w b:ι→ℝ)
    (wp:∀x,0≤w x) (bp:∀x,0≤b x) (low:Summable b) (high:Summable (fun x=>w x*b x)) :
    HasSum (fun f:Fin (k+1)→ι=>w (f a)*(∏i,b (f i))) ((∑'x,w x*b x)*(∑'x,b x)^k) := by
  let c:=fun (i:Fin (k+1)) (x:ι)=>if i=a then w x*b x else b x
  have cp (i) (x):0≤c i x:=by
    dsimp [c]
    split
    · exact mul_nonneg (wp x) (bp x)
    · exact bp x
  have cs(i):Summable (c i):=by by_cases hi:i=a <;> simp only [c,hi,if_true,if_false] <;> assumption
  have h:=tuple_hasSum (k+1) c cp cs
  have eqf (f:Fin (k+1)→ι) : (∏i,c i (f i))=w (f a)*(∏i,b (f i)) := by
    rw [Fin.prod_univ_succAbove (fun i=>b (f i)) a,Fin.prod_univ_succAbove (fun i=>c i (f i)) a]
    simp [c,Fin.succAbove_ne,mul_assoc]
  simp_rw [eqf] at h
  rw [Fin.prod_univ_succAbove _ a] at h
  simpa [c,Fin.succAbove_ne] using h

/-- Absolute summability and the tame bound for full Fourier series,
including unsymmetrical infinite spectra and arbitrary cover frequencies. -/
theorem series_convolution {ι:Type*} {k:ℕ} (freq A:ι→ℝ) (positive:∀x,0≤A x)
    (low:Summable (fun x=>weight (freq x)*A x))
    (high:Summable (fun x=>weight (freq x)^5*A x))
    (j:Fin (k+1)→ℕ) (ord:∑i,(j i-1)≤3) :
    let g:=fun f:Fin (k+1)→ι=>weight (∑i,freq (f i))*(∏i,|freq (f i)|^(j i)*A (f i))
    Summable g ∧ (∑'f,g f)≤((k+1:ℕ):ℝ)^2*(∑'x,weight (freq x)^5*A x)*(∑'x,weight (freq x)*A x)^k := by
  classical
  dsimp only
  let N:ℝ:=k+1
  let w:=fun x=>weight (freq x)
  let b:=fun x=>w x*A x
  let v:=fun x=>w x^4
  have wp(x):0≤w x:=by dsimp [w,weight];positivity
  have eq:(fun x=>v x*b x)=(fun x=>weight (freq x)^5*A x):=by funext x;dsimp [v,b,w];ring
  have vb:Summable (fun x=>v x*b x):=eq ▸ high
  have marked (a:Fin (k+1)):=marked_hasSum a v b (fun x=>pow_nonneg (wp x) _) (fun x=>mul_nonneg (wp x) (positive x)) low vb
  have major:= (hasSum_sum (s:=(univ:Finset (Fin (k+1)))) (fun i _=>marked i)).mul_left N
  have bound (f:Fin (k+1)→ι) : weight (∑i,freq (f i))*(∏i,|freq (f i)|^(j i)*A (f i))≤
      N*∑a,v (f a)*(∏i,b (f i)) := by
    have h:=tuple_bound (Nat.succ_pos k) (fun i=>freq (f i)) j ord
    have h':=mul_le_mul_of_nonneg_right h (Finset.prod_nonneg (s:=univ) (f:=fun i=>A (f i)) (fun i _=>positive _))
    rw [←Finset.sum_mul]
    dsimp [N,v,b,w]
    simpa only [prod_mul_distrib,Nat.cast_succ,mul_assoc] using h'
  have p (f:Fin (k+1)→ι):0≤weight (∑i,freq (f i))*(∏i,|freq (f i)|^(j i)*A (f i)) :=
    mul_nonneg (by unfold weight;positivity) (prod_nonneg (fun i _=>mul_nonneg (by positivity) (positive _)))
  have hg:=Summable.of_nonneg_of_le p bound major.summable
  refine ⟨hg,?_⟩
  calc
    _≤_:=hg.tsum_le_tsum bound major.summable
    _=_:=by
      rw [major.tsum_eq,eq]
      simp [N,b,w,pow_two,mul_assoc]

end LengthGrowth.RadialWiener
#print axioms LengthGrowth.RadialWiener.series_convolution
