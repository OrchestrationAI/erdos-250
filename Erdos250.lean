module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecificLimits.Fibonacci
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section


/-!
# Erdős Problem 250. Proof by evaluation at the poles
C. M. Hong

Only Mathlib is imported. This file does not import the earlier recursive
proof or invoke any previously asserted irrationality of this series.
The printed argument ends at paper_theorem and erdos250.
paired_theorem gives the same paired proof. product_theorem uses the earlier product bound.

S b is the number Z_b in the note. auxSum b n is its auxiliary sum S,
and form b n is L_n. All infinite sums have explicit convergence proofs.
-/
open Finset Filter Topology
noncomputable section
namespace E250
set_option maxHeartbeats 1800000

def Z (x : ℝ) : Prop := ∃ a : ℤ, x = a
lemma zn (a : ℕ) : Z a := ⟨a, by simp⟩
lemma z1 : Z 1 := ⟨1, by simp⟩
lemma z0 : Z 0 := ⟨0, by simp⟩
lemma Z.mul {x y} (hx : Z x) (hy : Z y) : Z (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b, by simp⟩
lemma Z.sub {x y} (hx : Z x) (hy : Z y) : Z (x-y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b, by simp⟩
lemma Z.add {x y} (hx : Z x) (hy : Z y) : Z (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b, by simp⟩
lemma Z.pow {x} (hx : Z x) (n : ℕ) : Z (x^n) := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨a^n, by simp⟩
lemma Z.neg {x} (hx : Z x) : Z (-x) := by simpa using z0.sub hx
variable {b : ℕ}
lemma base (hb : 2 ≤ b) : (2:ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
lemma gt (hb : 2 ≤ b) : 1 < (b : ℝ) := by linarith [base hb]
lemma bp (hb : 2 ≤ b) : 0 < (b : ℝ) := by linarith [gt hb]
lemma dp (hb : 2 ≤ b) (i : ℕ) : 0 < (b : ℝ)^(i+1)-1 :=
  sub_pos.mpr (one_lt_pow₀ (gt hb) (by omega))
def P (b n : ℕ) : ℝ := ∏ r ∈ range n, ((b : ℝ)^(r+1)-1)
lemma ps (b n) : P b (n+1) = P b n * ((b : ℝ)^(n+1)-1) := prod_range_succ _ _
@[simp] lemma pz (b) : P b 0 = 1 := by simp [P]
lemma pp (hb : 2 ≤ b) (n : ℕ) : 0 < P b n := prod_pos fun i _ => dp hb i
lemma zp (b n) : Z (P b n) := by
  induction n with
  | zero => simpa using z1
  | succ n ih => rw [ps]; exact ih.mul (((zn b).pow _).sub z1)

lemma divP (hb : 2 ≤ b) {i n : ℕ} (hi : i < n) : Z (P b n / ((b : ℝ)^(i+1)-1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [ps]
    by_cases h : i = n
    · subst i; rw [mul_div_cancel_right₀ _ (dp hb n).ne']; exact zp b n
    · rw [mul_div_right_comm]; exact (ih (by omega)).mul (((zn b).pow _).sub z1)

def N (b n : ℕ) (x : ℝ) : ℝ := ∏ r ∈ range n, (x-(b : ℝ)^(r+1))
lemma ns (b n x) : N b (n+1) x = N b n x * (x-(b : ℝ)^(n+1)) := prod_range_succ _ _
@[simp] lemma nz (b x) : N b 0 x = 1 := by simp [N]
def F (b n : ℕ) (x : ℝ) : ℝ := P b n / ∏ j ∈ range (n+1), ((b : ℝ)^j*x-1)
lemma fs (b n x) : F b (n+1) x = F b n x * (((b : ℝ)^(n+1)-1)/((b : ℝ)^(n+1)*x-1)) := by
  unfold F
  rw [ps,prod_range_succ _ (n+1),div_mul_div_comm]

@[simp] lemma fz (b x) : F b 0 x = 1/(x-1) := by simp [F]

lemma zsum (f : ℕ → ℝ) (n : ℕ) (h : ∀ i < n, Z (f i)) : Z (∑ i ∈ range n, f i) := by
  induction n with
  | zero => simpa using z0
  | succ n ih =>
    rw [sum_range_succ]
    exact (ih fun i hi => h i (by omega)).add (h n (by omega))

/-! ## The two series and convergence -/

def W (b k : ℕ) : ℝ := (b : ℝ)^(k+1)/((b : ℝ)^(k+1)-1)^2
def L (b k : ℕ) : ℝ := 1/((b : ℝ)^(k+1)-1)
def S (b : ℕ) := ∑' k, W b k
lemma big (hb : 2 ≤ b) (k : ℕ) : 2 ≤ (b : ℝ)^(k+1) :=
  (base hb).trans (by simpa using pow_le_pow_right₀ (gt hb).le (show 1 ≤ k+1 by omega))

lemma sw (hb : 2 ≤ b) : Summable (W b) := by
  apply Summable.of_nonneg_of_le _ _
    ((summable_geometric_of_lt_one (r:=(b : ℝ)⁻¹) (by positivity)
      (inv_lt_one_of_one_lt₀ (gt hb))).mul_left 4)
  · intro k; unfold W; positivity
  · intro k
    have h := big hb k
    have hx := dp hb k
    calc
      W b k ≤ 4 / (b : ℝ)^(k+1) := by
        unfold W; rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg (show 0 ≤ (b : ℝ)^(k+1)-2 by linarith)
          (show 0 ≤ 3*(b : ℝ)^(k+1)-2 by linarith)]
      _ ≤ _ := by
        rw [inv_pow,← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (by norm_num) (pow_pos (bp hb) _)
          (pow_le_pow_right₀ (gt hb).le (by omega))

lemma sl (hb : 2 ≤ b) : Summable (L b) := by
  apply Summable.of_nonneg_of_le _ _ (sw hb)
  · intro k; unfold L; have := dp hb k; positivity
  · intro k; unfold L W; have := dp hb k; field_simp; linarith

def ent (b d n : ℕ) : ℝ := if d ∣ n then ((n/d:ℕ):ℝ) * ((b : ℝ)⁻¹)^n else 0
lemma row (hb : 2 ≤ b) (k : ℕ) : HasSum (ent b (k+1)) (W b k) := by
  let f := fun r : ℕ => (k+1)*r
  have inj : Function.Injective f := fun _ _ h => Nat.eq_of_mul_eq_mul_left (by omega : 0 < k+1) h
  have hz : ∀ n ∉ Set.range f, ent b (k+1) n = 0 := by
    intro n hn; exact if_neg (fun ⟨r,hr⟩ => hn ⟨r,hr.symm⟩)
  apply (inj.hasSum_iff hz).mp
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := ((b : ℝ)^(k+1))⁻¹)
    (by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        exact inv_lt_one_of_one_lt₀ (by linarith [big hb k]))
  convert h using 1
  · funext n
    simp only [Function.comp_apply,f,ent,if_pos (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ (Nat.succ_pos k),pow_mul,inv_pow]
  · have := dp hb k
    have hn : 1-(b : ℝ)^(k+1) ≠ 0 := by linarith
    have hp := bp hb
    unfold W
    field_simp

def sigma (n : ℕ) := ∑ d ∈ n.divisors, d
lemma column (b n : ℕ) : ∑' k, ent b (k+1) n = (sigma n : ℝ) * (b : ℝ)⁻¹^n := by
  have h : HasSum (fun k => ent b k n) ((sigma n : ℝ) * (b : ℝ)⁻¹^n) := by
    by_cases hn : n = 0
    · subst n; simp [ent,sigma]
    have hh : HasSum (fun k => ent b k n) (∑ k ∈ n.divisors, ent b k n) := hasSum_sum_of_ne_finset_zero (s:=n.divisors) (f:=fun k => ent b k n)
      (fun k hk => if_neg (fun hd => hk (Nat.mem_divisors.mpr ⟨hd,hn⟩)))
    convert hh using 1
    unfold sigma
    rw [Nat.cast_sum,← Nat.sum_div_divisors n (fun i => (i:ℝ)),sum_mul]
    exact sum_congr rfl fun k hk => (if_pos (Nat.mem_divisors.mp hk).1).symm
  have hz : ent b 0 n = 0 := by simp [ent]
  simpa [hz] using ((hasSum_nat_add_iff' 1).mpr h).tsum_eq

theorem lambert (hb : 2 ≤ b) :
    HasSum (fun n => (sigma n : ℝ) / (b : ℝ)^n) (S b) := by
  let f := fun k => ent b (k+1)
  have h : Summable (Function.uncurry f) := by
    apply (summable_prod_of_nonneg (fun a => by
      simp only [Function.uncurry,f,ent,Pi.zero_apply]; split <;> positivity)).mpr
    refine ⟨fun k => (row hb k).summable, ?_⟩
    simpa only [Function.uncurry,f,(show ∀ k, ∑' n, ent b (k+1) n = W b k from
      fun k => (row hb k).tsum_eq)] using sw hb
  have hs := h.prod_symm.prod.hasSum
  simp only [Function.uncurry,Prod.swap_prod_mk,f] at hs
  rw [h.tsum_comm] at hs
  simp only [f,column,show ∀ k, ∑' n, ent b (k+1) n = W b k from
      fun k => (row hb k).tsum_eq,inv_pow,← div_eq_mul_inv] at hs
  exact hs

/-! ## Exponent arithmetic and the two coefficients -/

def T : ℕ → ℕ
| 0 => 0
| n+1 => T n + (n+1)
def U (n : ℕ) := T n - n
lemma tge (n) : n ≤ T n := by cases n <;> simp [T]
lemma ut (n) : U n + T n = n*n := by
  have h : T n + T n = n*n+n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [T]; nlinarith
  unfold U
  have := tge n
  omega
lemma te (n i : ℕ) (hi : i ≤ n) : i*n ≤ U n + T i := by
  have ht : T i + T i = i*i+i := by
    have h := ut i
    unfold U at h
    have := tge i
    omega
  have hn : U n+U n+n = n*n := by
    have h := ut n
    unfold U at *
    have := tge n
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
  have hd : d ≤ d*d := by cases d <;> nlinarith
  nlinarith

lemma numer (hb : 2 ≤ b) (n i : ℕ) :
    N b n ((b : ℝ)^i)⁻¹ = (-1:ℝ)^n * P b (n+i) / (P b i * (b : ℝ)^(i*n)) := by
  have pi' := pp hb i
  have h := bp hb
  induction n with
  | zero => simp [div_self pi'.ne']
  | succ n ih =>
    rw [ns,ih,show n+1+i=n+i+1 by omega,ps,show n+i+1=i+(n+1) by omega,
      pow_add, Nat.mul_succ,pow_add,pow_succ (-1:ℝ)]
    field_simp
    ring

/-- The printed Gaussian coefficient, used only when i ≤ n. -/
def qBin (b n i : ℕ) : ℝ := P b n / (P b i * P b (n-i))

lemma qBin_rec (hb : 2 ≤ b) {n i : ℕ} (hi : i < n) :
    qBin b (n+1) (i+1) = qBin b n i + (b:ℝ)^(i+1) * qBin b n (i+1) := by
  obtain ⟨d,hd⟩ : ∃ d, n = d+(i+1) := ⟨n-(i+1),by omega⟩
  have := pp hb i
  have := pp hb d
  have := dp hb i
  have := dp hb d
  unfold qBin
  rw [Nat.succ_sub_succ, show n-i=d+1 by omega, show n-(i+1)=d by omega,
    ps b n,ps b i,ps b d,show n+1=d+1+(i+1) by omega,pow_add]
  field_simp
  ring

lemma qBin_int (hb : 2 ≤ b) {n i : ℕ} (hi : i ≤ n) : Z (qBin b n i) := by
  induction n generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    simpa [qBin] using z1
  | succ n ih =>
    cases i with
    | zero => simpa [qBin,div_self (pp hb (n+1)).ne'] using z1
    | succ i =>
      by_cases he : i = n
      · subst i; simpa [qBin,div_self (pp hb (n+1)).ne'] using z1
      rw [qBin_rec hb (by omega : i < n)]
      exact (ih (by omega : i ≤ n)).add
        (((zn b).pow (i+1)).mul (ih (by omega : i+1 ≤ n)))

lemma gaussian (hb : 2 ≤ b) (n i : ℕ) : Z (P b (n+i)/(P b n*P b i)) := by
  simpa [qBin] using qBin_int hb (show n ≤ n+i by omega)

lemma za (hb : 2 ≤ b) {n i} (hi : i ≤ n) :
    Z ((b : ℝ)^(U n)*(b : ℝ)^(T i)*N b n ((b : ℝ)^i)⁻¹ / P b n) := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (te n i hi)
  convert (((zn b).pow d).mul ((z1.neg.pow n).mul (gaussian hb n i))) using 1
  rw [numer hb,← pow_add,hd,pow_add]
  have := bp hb
  have := pp hb i
  have := pp hb n
  field_simp

def coeffB (b n i : ℕ) : ℝ := (-1:ℝ)^i * (b:ℝ)^(T i) * qBin b n i
def coeffA (b n i : ℕ) : ℝ :=
  (-1:ℝ)^(n-i) * ((b:ℝ)^(T i) / (b:ℝ)^(i*n)) * qBin b (n+i) i * qBin b n i

lemma coeffA_eq (hb : 2 ≤ b) {n i : ℕ} (hi : i ≤ n) :
    coeffA b n i = coeffB b n i * N b n ((b:ℝ)^i)⁻¹ / P b n := by
  have he : (-1:ℝ)^i * (-1:ℝ)^n = (-1:ℝ)^(n-i) := by
    rw [←pow_add,show i+n=2*i+(n-i) by omega,pow_add,pow_mul]; norm_num
  have ha : qBin b (n+i) i = P b (n+i)/(P b i*P b n) := by simp [qBin]
  rw [coeffA,coeffB,ha,numer hb,←he]
  have := pp hb i
  have := pp hb n
  have := bp hb
  field_simp

def Q (b n : ℕ) (x : ℝ) := ∏ j ∈ range (n+1), ((b:ℝ)^j*x-1)

/-! ## Removing the pole and verifying the polynomial identities -/

section Interpolation
open Polynomial
def withoutPole (b n i : ℕ) : ℝ[X] :=
  ∏ j ∈ (range (n+1)).erase i, (C ((b:ℝ)^j) * X - 1)

lemma eval_omit (b n i : ℕ) (x : ℝ) :
    eval x (withoutPole b n i) = ∏ j ∈ (range (n+1)).erase i, ((b:ℝ)^j*x-1) := by
  simp [withoutPole,eval_prod]

lemma left_factors (hb : 2 ≤ b) (i : ℕ) :
    ∏ j ∈ range i, ((b:ℝ)^j*((b:ℝ)^i)⁻¹-1) = (-1:ℝ)^i * P b i / (b:ℝ)^(T i) := by
  have hp := bp hb
  have H : ∏ j ∈ range i, (-(((b:ℝ)^(j+1)-1)/(b:ℝ)^(j+1))) =
      (-1:ℝ)^i * P b i / (b:ℝ)^(T i) := by
    induction i with
    | zero => simp [T]
    | succ i ih =>
      rw [prod_range_succ,ih,ps,T,pow_add _ (T i),pow_succ (-1:ℝ)]
      field_simp
  rw [←H,←prod_range_reflect (fun j => (b:ℝ)^j*((b:ℝ)^i)⁻¹-1)]
  apply prod_congr rfl
  intro j hj
  have he : (b:ℝ)^i = (b:ℝ)^(i-1-j)*(b:ℝ)^(j+1) := by
    rw [←pow_add, show i-1-j+(j+1) = i by have := mem_range.mp hj; omega]
  rw [he]
  field_simp
  ring

theorem pole_product (hb : 2 ≤ b) {n i : ℕ} (hi : i ≤ n) :
    eval ((b:ℝ)^i)⁻¹ (withoutPole b n i) =
      (-1:ℝ)^i * P b i / (b:ℝ)^(T i) * P b (n-i) := by
  let f := fun j : ℕ => if j=i then (1:ℝ) else (b:ℝ)^j*((b:ℝ)^i)⁻¹-1
  have he : eval ((b:ℝ)^i)⁻¹ (withoutPole b n i) = ∏ j ∈ range (n+1), f j := by
    rw [eval_omit,←mul_prod_erase _ f (mem_range.mpr (Nat.lt_succ_of_le hi)),
      show f i = 1 by simp [f],one_mul]
    exact prod_congr rfl fun j hj => (if_neg (mem_erase.mp hj).1).symm
  rw [he,show n+1=i+((n-i)+1) by omega,prod_range_add,prod_range_succ']
  have he1 : ∏ j ∈ range i, f j = ∏ j ∈ range i, ((b:ℝ)^j*((b:ℝ)^i)⁻¹-1) :=
    prod_congr rfl fun j hj => if_neg (mem_range.mp hj).ne
  have he2 : ∏ j ∈ range (n-i), f (i+(j+1)) = P b (n-i) := by
    apply prod_congr rfl
    intro j _
    unfold f
    rw [if_neg (by omega),pow_add _ i]
    have := bp hb
    field_simp
  rw [he1,he2, left_factors hb,show f (i+0)=1 by simp [f],mul_one]

lemma eval_B (hb : 2 ≤ b) {n i : ℕ} (hi : i ≤ n) :
    coeffB b n i * eval ((b:ℝ)^i)⁻¹ (withoutPole b n i) = P b n := by
  have := bp hb
  have := pp hb i
  have := pp hb (n-i)
  rw [pole_product hb hi,coeffB,qBin]
  have hsign : (-1:ℝ)^i * (-1:ℝ)^i = 1 := by
    rw [←sq,←pow_mul,Nat.mul_comm,pow_mul]; norm_num
  field_simp
  nlinarith [congrArg (fun t : ℝ => t * P b n) hsign]

lemma eval_A (hb : 2 ≤ b) {n i : ℕ} (hi : i ≤ n) :
    coeffA b n i * eval ((b:ℝ)^i)⁻¹ (withoutPole b n i) = N b n ((b:ℝ)^i)⁻¹ := by
  rw [coeffA_eq hb hi,div_mul_eq_mul_div,mul_right_comm,eval_B hb hi,
    mul_div_cancel_left₀ _ (pp hb n).ne']


lemma deg_omit {n i : ℕ} (hi : i ≤ n) : (withoutPole b n i).natDegree ≤ n := by
  unfold withoutPole
  apply (natDegree_prod_le _ _).trans
  apply le_trans (b:=∑ _ ∈ (range (n+1)).erase i, 1)
  · apply sum_le_sum
    intro j _
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp)
  simp [card_erase_of_mem (mem_range.mpr (Nat.lt_succ_of_le hi))]

/-- Clear the denominator and compare degree-at-most-n polynomials at
the n+1 distinct poles. -/
lemma interpolate (hb : 2 ≤ b) {n : ℕ} (p : ℝ[X]) (a : ℕ → ℝ)
    (hd : p.natDegree ≤ n)
    (ha : ∀ i ≤ n, a i * eval ((b:ℝ)^i)⁻¹ (withoutPole b n i) = eval ((b:ℝ)^i)⁻¹ p) :
    p = ∑ i ∈ range (n+1), C (a i) * withoutPole b n i := by
  let f : Fin (n+1) → ℝ := fun i => ((b:ℝ)^i.val)⁻¹
  have inj : Function.Injective f := by
    intro i j h
    exact Fin.ext ((pow_right_strictMono₀ (gt hb)).injective (inv_injective h))
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ inj
  · intro i
    rw [eval_finsetSum,sum_eq_single_of_mem i.val (mem_range.mpr i.isLt),eval_mul,eval_C]
    · exact (ha i.val (Nat.le_of_lt_succ i.isLt)).symm
    intro j _ hj
    rw [eval_mul,eval_omit,prod_eq_zero (mem_erase.mpr
      ⟨Ne.symm hj,mem_range.mpr i.isLt⟩),mul_zero]
    unfold f
    have := bp hb
    rw [mul_inv_cancel₀ (by positivity),sub_self]
  rw [Fintype.card_fin]
  apply Nat.lt_succ_of_le
  refine max_le hd (natDegree_sum_le_of_forall_le _ _ fun i hi => ?_)
  exact (natDegree_C_mul_le _ _).trans (deg_omit (Nat.le_of_lt_succ (mem_range.mp hi)))

lemma recover {n : ℕ} (hb : 2 ≤ b) (a : ℕ → ℝ) (p : ℝ[X])
    (he : p = ∑ i ∈ range (n+1), C (a i) * withoutPole b n i) {x : ℝ} (hx : 1 < x) :
    eval x p / Q b n x = ∑ i ∈ range (n+1), a i / ((b:ℝ)^i*x-1) := by
  have hp (j : ℕ) : 0 < (b:ℝ)^j*x-1 := sub_pos.mpr <|
    hx.trans_le (le_mul_of_one_le_left (by linarith) (one_le_pow₀ (gt hb).le))
  rw [he,eval_finsetSum,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro i hi
  have hz : 0 < ∏ j ∈ (range (n+1)).erase i, ((b:ℝ)^j*x-1) :=
    prod_pos fun j _ => hp j
  rw [←div_eq_mul_inv,eval_mul,eval_C,eval_omit,Q,←prod_erase_mul _ _ hi]
  rw [div_mul_eq_div_div,mul_div_cancel_right₀ _ hz.ne']

theorem partial_B_poles (hb : 2 ≤ b) {x : ℝ} (hx : 1 < x) (n : ℕ) :
    P b n / Q b n x = ∑ i ∈ range (n+1), coeffB b n i / ((b:ℝ)^i*x-1) := by
  have he := interpolate hb (n:=n) (C (P b n)) (coeffB b n) (by simp)
    (fun i hi => by rw [eval_B hb hi,eval_C])
  simpa only [eval_C] using recover hb _ _ he hx

theorem partial_A_poles (hb : 2 ≤ b) {x : ℝ} (hx : 1 < x) (n : ℕ) :
    N b n x / Q b n x = ∑ i ∈ range (n+1), coeffA b n i / ((b:ℝ)^i*x-1) := by
  let p : ℝ[X] := ∏ j ∈ range n, (X - C ((b:ℝ)^(j+1)))
  have hd : p.natDegree ≤ n := by
    unfold p
    apply (natDegree_prod_le _ _).trans
    simp only [natDegree_X_sub_C]; simp
  have heval (y : ℝ) : eval y p = N b n y := by simp [p,eval_prod,N]
  have he := interpolate hb p (coeffA b n) hd (fun i hi => by rw [eval_A hb hi,heval])
  rw [←heval]
  exact recover hb _ _ he hx

end Interpolation

/-! ## Diagonal and off-diagonal kernel sums -/

def K (b i j k : ℕ) : ℝ :=
  (b : ℝ)^(k+1) / (((b : ℝ)^i*(b : ℝ)^(k+1)-1)*((b : ℝ)^j*(b : ℝ)^(k+1)-1))

def kernelSum (b i j : ℕ) : ℝ := ∑' k, K b i j k

theorem diagonal (hb : 2 ≤ b) (i : ℕ) :
    HasSum (K b i i) ((S b - ∑ k ∈ range i, W b k) / (b:ℝ)^i) := by
  have h := ((hasSum_nat_add_iff' i).mpr (sw hb).hasSum).div_const ((b:ℝ)^i)
  apply h.congr_fun
  intro k
  unfold K W
  rw [show k+i+1=i+(k+1) by omega,pow_add _ i]
  have := bp hb
  rw [div_right_comm, mul_div_cancel_left₀ _ (by positivity : (b:ℝ)^i ≠ 0)]
  ring

theorem off_diagonal (hb : 2 ≤ b) {i j : ℕ} (hij : i < j) :
    HasSum (K b i j) ((∑ k ∈ Ico i j, L b k) / ((b:ℝ)^j-(b:ℝ)^i)) := by
  have hs (l : ℕ) := (hasSum_nat_add_iff' l).mpr (sl hb).hasSum
  have h := ((hs i).sub (hs j)).div_const ((b:ℝ)^j - (b:ℝ)^i)
  rw [←sum_range_add_sum_Ico (L b) hij.le,show
      (∑' k, L b k) - ∑ k ∈ range i, L b k -
        ((∑' k, L b k) - ((∑ k ∈ range i, L b k) + ∑ k ∈ Ico i j, L b k)) =
          ∑ k ∈ Ico i j, L b k by ring] at h
  apply h.congr_fun
  intro k
  unfold L K
  rw [show k+i+1=i+(k+1) by omega,show k+j+1=j+(k+1) by omega,pow_add _ i,pow_add _ j]
  have hi : (b:ℝ)^i*(b:ℝ)^(k+1)-1 ≠ 0 := by
    rw [←pow_add,←Nat.add_assoc]; exact (dp hb _).ne'
  have hj : (b:ℝ)^j*(b:ℝ)^(k+1)-1 ≠ 0 := by
    rw [←pow_add,←Nat.add_assoc]; exact (dp hb _).ne'
  have hd := sub_pos.mpr (pow_lt_pow_right₀ (gt hb) hij)
  rw [div_sub_div _ _ hi hj,eq_div_iff hd.ne',div_mul_eq_mul_div]
  congr 1
  ring

lemma symmK (b i j : ℕ) : K b i j = K b j i := by
  funext k
  unfold K
  rw [mul_comm ((b:ℝ)^i*(b:ℝ)^(k+1)-1)]

lemma kernel_converges (hb : 2 ≤ b) (i j : ℕ) : HasSum (K b i j) (kernelSum b i j) := by
  unfold kernelSum
  rcases lt_trichotomy i j with h|rfl|h
  · exact (off_diagonal hb h).summable.hasSum
  · exact (diagonal hb i).summable.hasSum
  · rw [symmK b i j]; exact (off_diagonal hb h).summable.hasSum

/-- The additive group ℤ Z_b + ℤ of the paper. S b in the base file is Z_b. -/
def Linear (b : ℕ) (x : ℝ) := ∃ a d : ℤ, x = a * S b + d
lemma Linear.ofZ {x : ℝ} (hx : Z x) : Linear b x := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨0,a,by simp⟩
lemma Linear.add {x y : ℝ} (hx : Linear b x) (hy : Linear b y) : Linear b (x+y) := by
  obtain ⟨a,d,rfl⟩ := hx
  obtain ⟨a',d',rfl⟩ := hy
  exact ⟨a+a',d+d',by push_cast;ring⟩
lemma Linear.scale {x y : ℝ} (hx : Linear b x) (hy : Z y) : Linear b (y*x) := by
  obtain ⟨a,d,rfl⟩ := hx
  obtain ⟨e,rfl⟩ := hy
  exact ⟨e*a,e*d,by push_cast;ring⟩
lemma lin_sum (n : ℕ) (f : ℕ → ℝ) (h : ∀ i < n, Linear b (f i)) :
    Linear b (∑ i ∈ range n, f i) := by
  induction n with
  | zero => rw [sum_range_zero]; exact Linear.ofZ z0
  | succ n ih =>
    rw [sum_range_succ]
    exact (ih fun i hi => h i (by omega)).add (h n (by omega))

lemma off_clear (hb : 2 ≤ b) {n i j : ℕ} (hi : i < j) (hj : j ≤ n) :
    Z (P b n^2 * (b:ℝ)^i * kernelSum b i j) := by
  obtain ⟨d,hd⟩ : ∃ d, j=i+(d+1) := ⟨j-i-1,by omega⟩
  have hz (l : ℕ) (hl : l ≤ n) : Z (P b n * ∑ k ∈ range l, L b k) := by
    rw [mul_sum]
    apply zsum
    intro k hk
    simpa [L,div_eq_mul_inv] using divP hb (show k < n by omega)
  have he : Z (P b n * ∑ k ∈ Ico i j, L b k) := by
    convert (hz j hj).sub (hz i (by omega)) using 1
    rw [←sum_range_add_sum_Ico (L b) hi.le]
    ring
  have h1 := (divP hb (show d < n by omega)).mul he
  have hp := bp hb
  have hpos := dp hb d
  unfold kernelSum
  rw [(off_diagonal hb hi).tsum_eq,show (b:ℝ)^j-(b:ℝ)^i=(b:ℝ)^i*((b:ℝ)^(d+1)-1) by
    rw [hd,pow_add _ i];ring]
  convert h1 using 1
  field_simp

lemma diag_clear (hb : 2 ≤ b) {n i : ℕ} (hi : i ≤ n) :
    Linear b (P b n^2 * (b:ℝ)^i * kernelSum b i i) := by
  have hz : Z (P b n^2 * ∑ k ∈ range i, W b k) := by
    rw [mul_sum]
    apply zsum
    intro k hk
    convert (((zn b).pow (k+1)).mul ((divP hb (show k < n by omega)).pow 2)) using 1
    unfold W
    rw [div_pow]; ring
  have := bp hb
  unfold kernelSum
  rw [(diagonal hb i).tsum_eq,mul_assoc,mul_div_cancel₀ _ (by positivity : (b:ℝ)^i ≠ 0),mul_sub]
  obtain ⟨a,ha⟩ := (zp b n).pow 2
  obtain ⟨d,hd⟩ := hz
  exact ⟨a,-d,by rw [hd,ha];push_cast;ring⟩

/-! ## Ordered denominators and the exact linear form -/

def term (b n k : ℕ) : ℝ :=
  (b:ℝ)^(k+1) * N b n ((b:ℝ)^(k+1)) / Q b n ((b:ℝ)^(k+1)) ^ 2

def auxSum (b n : ℕ) := ∑' k, term b n k
def form (b n : ℕ) := (b:ℝ)^(U n)*P b n^3 * auxSum b n

lemma summand_product (hb : 2 ≤ b) (n k : ℕ) :
    P b n * term b n k = ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
      coeffA b n i * coeffB b n j * K b i j k := by
  let x := (b:ℝ)^(k+1)
  have hx : 1 < x := by unfold x; linarith [big hb k]
  calc
    _ = x * ((N b n x / Q b n x) * (P b n / Q b n x)) := by
      unfold term x; ring
    _ = _ := by
      rw [partial_A_poles hb hx,partial_B_poles hb hx,sum_mul,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum,mul_sum]
      apply sum_congr rfl
      intro j _
      unfold x K
      rw [div_mul_div_comm]
      ring

lemma product_hasSum (hb : 2 ≤ b) (n : ℕ) :
    HasSum (fun k => P b n * term b n k)
      (∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
         coeffA b n i * coeffB b n j * kernelSum b i j) := by
  simp_rw [summand_product hb]
  apply hasSum_sum
  intro i _
  apply hasSum_sum
  intro j _
  exact (kernel_converges hb i j).mul_left _

lemma term_hasSum (hb : 2 ≤ b) (n : ℕ) : HasSum (term b n) (auxSum b n) := by
  have h := (product_hasSum hb n).div_const (P b n)
  simp only [mul_div_cancel_left₀ _ (pp hb n).ne'] at h
  exact h.summable.hasSum

theorem product_formula (hb : 2 ≤ b) (n : ℕ) :
    P b n * auxSum b n = ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
      coeffA b n i * coeffB b n j * kernelSum b i j :=
  ((term_hasSum hb n).mul_left _).unique (product_hasSum hb n)

lemma scaledA_int (hb : 2 ≤ b) {i n : ℕ} (hi : i ≤ n) :
    Z ((b:ℝ)^(U n) * coeffA b n i) := by
  convert ((z1.neg.pow i).mul (qBin_int hb hi)).mul (za hb hi) using 1
  rw [coeffA_eq hb hi,coeffB]
  ring

theorem ordered_clear (hb : 2 ≤ b) {i j n : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    Linear b ((b:ℝ)^(U n)*P b n^2*(coeffA b n i*coeffB b n j*kernelSum b i j)) := by
  have hm : Linear b (P b n^2*(b:ℝ)^(min i j)*kernelSum b i j) := by
    rcases lt_trichotomy i j with h|rfl|h
    · rw [min_eq_left h.le]; exact Linear.ofZ (off_clear hb h hj)
    · rw [min_self]; exact diag_clear hb hi
    · rw [min_eq_right h.le,kernelSum,symmK b i j]
      exact Linear.ofZ (off_clear hb h hi)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le ((min_le_right i j).trans (tge j))
  have hB := ((z1.neg.pow j).mul (qBin_int hb hj)).mul ((zn b).pow d)
  convert hm.scale ((scaledA_int hb hi).mul hB) using 1
  rw [coeffB,hd,pow_add]
  ring

theorem form_linear (hb : 2 ≤ b) (n : ℕ) : Linear b (form b n) := by
  have he : form b n = (b:ℝ)^(U n)*P b n^2*(P b n*auxSum b n) := by
    unfold form; ring
  rw [he,product_formula hb,mul_sum]
  apply lin_sum
  intro i hi
  rw [mul_sum]
  apply lin_sum
  intro j hj
  exact ordered_clear hb (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hj)

/-! ## Tail estimates and the strict upper bound -/

lemma pbound (hb : 2 ≤ b) (n : ℕ) : P b n ≤ (b : ℝ)^(T n) := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    rw [ps,T,pow_add _ (T n)]
    exact mul_le_mul ih (sub_le_self _ zero_le_one) (dp hb n).le (by positivity)

lemma fb (hb : 2 ≤ b) {x : ℝ} (hx : 2 ≤ x) (n : ℕ) :
    0 < F b n x ∧ F b n x ≤ 2/x^(n+1) := by
  have hx' : 0 < x := by linarith
  induction n with
  | zero =>
    rw [fz,pow_one]
    have : 0 < x-1 := by linarith
    constructor
    · positivity
    · field_simp; linarith
  | succ n ih =>
    rw [fs]
    have hd := dp hb n
    have he : 0 < (b : ℝ)^(n+1)*x-1 := by nlinarith
    have hr : ((b : ℝ)^(n+1)-1)/((b : ℝ)^(n+1)*x-1) ≤ 1/x := by
      rw [div_le_div_iff₀ he hx']; nlinarith
    refine ⟨mul_pos ih.1 (div_pos hd he),?_⟩
    refine (mul_le_mul ih.2 hr (div_pos hd he).le (by positivity)).trans ?_
    rw [div_mul_div_comm,pow_succ x (n+1),mul_one]

lemma nb (hb : 2 ≤ b) {n k : ℕ} (hk : n ≤ k) :
    0 < N b n ((b : ℝ)^(k+1)) ∧ N b n ((b : ℝ)^(k+1)) ≤ ((b : ℝ)^(k+1))^n := by
  have hh (r : ℕ) (hr : r ∈ range n) : 0 < (b : ℝ)^(k+1) - (b : ℝ)^(r+1) := by
    rw [mem_range] at hr
    exact sub_pos.mpr (pow_lt_pow_right₀ (gt hb) (by omega))
  refine ⟨prod_pos hh,?_⟩
  unfold N
  simpa using prod_le_prod₀ (fun r hr => (hh r hr).le)
    (fun r _ => sub_le_self ((b : ℝ)^(k+1)) (by positivity : 0 ≤ (b : ℝ)^(r+1)))

lemma triangle (n : ℕ) :
    2*T n = n*(n+1) ∧ 2*U n = n*(n-1) := by
  have hh := ut n
  have hl := tge n
  unfold U at *
  have he : n*(n-1) + n = n*n := by
    cases n with
    | zero => simp
    | succ n => simp; ring
  rw [Nat.mul_succ]
  omega

lemma fractions (n : ℕ) : T n = n*(n+1)/2 ∧ U n = n*(n-1)/2 := by
  rw [←(triangle n).1,←(triangle n).2]
  simp

lemma P_strict (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n) : P b n < (b:ℝ)^(T n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [ps,T,pow_add _ (T k)]
  exact (mul_le_mul_of_nonneg_right (pbound hb k) (dp hb k).le).trans_lt
    (mul_lt_mul_of_pos_left (sub_lt_self _ zero_lt_one) (pow_pos (bp hb) _))

lemma weierstrass (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (n : ℕ) :
    1 - ∑ j ∈ range n, f j ≤ ∏ j ∈ range n, (1 - f j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,prod_range_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (hf n).2))
    have h0 := sum_nonneg (s:=range n) (f:=f) fun j _ => (hf j).1
    nlinarith [(hf n).1]

lemma geometric_two (hb : 2 ≤ b) : (1-(b:ℝ)⁻¹)⁻¹ ≤ 2 := by
  have h := bp hb
  have hi := inv_lt_one_of_one_lt₀ (gt hb)
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  field_simp
  linarith [base hb]

lemma denom_product (hb : 2 ≤ b) {x : ℝ} (hx : 4 ≤ x) (n : ℕ) :
    (1:ℝ)/2 ≤ ∏ j ∈ range (n+1), (1 - 1 / ((b:ℝ)^j*x)) := by
  have hx' : 0 < x := by linarith
  have hp := bp hb
  let f := fun j : ℕ => 1 / ((b:ℝ)^j*x)
  have hf (j : ℕ) : 0 ≤ f j ∧ f j ≤ 1 := by
    refine ⟨by unfold f; positivity,?_⟩
    unfold f
    rw [div_le_iff₀ (by positivity),one_mul]
    nlinarith [one_le_pow₀ (gt hb).le (n:=j)]
  have hs : HasSum f ((1-(b:ℝ)⁻¹)⁻¹ / x) := by
    have hh := (hasSum_geometric_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (gt hb))).div_const x
    convert hh using 1
    funext j
    simp [f,inv_pow,div_eq_mul_inv,mul_comm]
  have he := hs.summable.sum_le_tsum (range (n+1)) (fun j _ => (hf j).1)
  rw [hs.tsum_eq] at he
  have h1 : (1-(b:ℝ)⁻¹)⁻¹ / x ≤ 1/2 := by
    rw [div_le_iff₀ hx']; linarith [geometric_two hb]
  apply le_trans _ (weierstrass f hf (n+1))
  linarith

theorem Q_lower (hb : 2 ≤ b) {x : ℝ} (hx : 4 ≤ x) (n : ℕ) :
    (b:ℝ)^(T n) * x^(n+1) / 2 ≤ Q b n x := by
  have hp := bp hb
  have hx' : 0 < x := by linarith
  have e : T n = ∑ i ∈ range (n+1), i := by rw [sum_range_id,(fractions n).1];simp [Nat.mul_comm]
  have pf : (∏ i ∈ range (n+1), (b:ℝ)^i * x) = (b:ℝ)^(T n)*x^(n+1) := by
    rw [prod_mul_distrib,prod_pow_eq_pow_sum,←e,prod_const,card_range]
  rw [div_eq_mul_one_div]
  apply le_trans (mul_le_mul_of_nonneg_left (denom_product hb hx n) (by positivity :
    0 ≤ (b:ℝ)^(T n)*x^(n+1)))
  apply le_of_eq
  rw [←pf,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [mul_sub,mul_one,mul_div_cancel₀ _ (by positivity)]


lemma tail_positive (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    0 < term b n (k+n) ∧
    term b n (k+n) ≤ 4 / (b:ℝ)^(n*(n+1)+(k+n+1)*(n+1)) := by
  let x := (b:ℝ)^(k+n+1)
  have hx : 4 ≤ x := by
    have h1 := pow_le_pow_left₀ (by norm_num) (base hb) 2
    exact le_trans (by norm_num : (4:ℝ) ≤ 2^2)
      (h1.trans (pow_le_pow_right₀ (gt hb).le (by omega)))
  have hp := bp hb
  have hx' : 0 < x := by linarith
  have hq := Q_lower hb hx n
  have hq' : 0 < Q b n x := lt_of_lt_of_le (by positivity) hq
  obtain ⟨h1,h2⟩ := nb hb (show n ≤ k+n by omega)
  change 0 < N b n x at h1
  change N b n x ≤ x^n at h2
  change 0 < x * N b n x / Q b n x ^ 2 ∧ x * N b n x / Q b n x ^ 2 ≤ _
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ x * x^n / ((b:ℝ)^(T n) * x^(n+1) / 2)^2 := by gcongr
    _ = 4 / ((b:ℝ)^(T n*2) * x^(n+1)) := by
      rw [pow_mul,pow_succ x]
      field_simp
      ring
    _ = _ := by
      rw [Nat.mul_comm (T n) 2,(triangle n).1,show x^(n+1) = (b:ℝ)^((k+n+1)*(n+1)) from
        (pow_mul _ _ _).symm,←pow_add]

lemma term_vanish {n k : ℕ} (hk : k < n) : term b n k = 0 := by
  have h : N b n ((b:ℝ)^(k+1)) = 0 := prod_eq_zero (mem_range.mpr hk) (sub_self _)
  simp [term,h]

lemma term_tail (hb : 2 ≤ b) (n : ℕ) :
    HasSum (fun k => term b n (k+n)) (auxSum b n) := by
  have h := (hasSum_nat_add_iff' n).mpr (term_hasSum hb n)
  rw [sum_eq_zero (fun k hk => term_vanish (mem_range.mp hk)),sub_zero] at h
  exact h

theorem aux_estimate (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    0 < auxSum b n ∧ auxSum b n ≤ 8 / (b:ℝ)^(2*n^2+3*n+1) := by
  have hh := term_tail hb n
  have hp := bp hb
  constructor
  · rw [←hh.tsum_eq]
    exact hh.summable.tsum_pos (fun k => (tail_positive hb hn k).1.le) 0 (tail_positive hb hn 0).1
  let C := 4 / (b:ℝ)^(2*n^2+3*n+1)
  have hg := (hasSum_geometric_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (gt hb))).mul_left C
  apply le_trans (hasSum_le _ hh hg)
  · unfold C
    apply le_trans (mul_le_mul_of_nonneg_left (geometric_two hb) (by positivity :
      0 ≤ 4 / (b:ℝ)^(2*n^2+3*n+1)))
    exact le_of_eq (by ring)
  intro k
  apply le_trans (tail_positive hb hn k).2
  change _ ≤ C * ((b:ℝ)⁻¹)^k
  unfold C
  rw [inv_pow,←div_eq_mul_inv,←div_mul_eq_div_div,←pow_add]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact pow_le_pow_right₀ (gt hb).le (by nlinarith)

theorem product_bound (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    0 < form b n ∧ form b n < 8 / (b:ℝ)^(2*n+1) := by
  obtain ⟨hpos,hu⟩ := aux_estimate hb hn
  have hp := bp hb
  have hp' := pp hb n
  have hT : U n + T n * 3 = 2*n^2+n := by
    nlinarith [(triangle n).1,ut n]
  unfold form
  refine ⟨by positivity,?_⟩
  calc
    _ < (b:ℝ)^(U n) * ((b:ℝ)^(T n))^3 * auxSum b n :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ (P_strict hb hn) hp'.le (by decide)) (by positivity)) hpos
    _ ≤ (b:ℝ)^(U n) * ((b:ℝ)^(T n))^3 * (8 / (b:ℝ)^(2*n^2+3*n+1)) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = 8 / (b:ℝ)^(2*n+1) := by
      rw [←pow_mul,←pow_add,hT,show 2*n^2+3*n+1=2*n^2+n+(2*n+1) by ring,
        pow_add _ (2*n^2+n)]
      field_simp

/-- The estimate used in the manuscript, derived independently
of the product inequality. -/
theorem paired_estimate (hb : 2 ≤ b) (n : ℕ) :
    P b n ^ 2 * auxSum b n ≤ 8 / (b:ℝ)^((n+1)^2) := by
  have hp := bp hb
  have hh := (term_tail hb n).mul_left (P b n ^ 2)
  let C := 4 / (b:ℝ)^((n+1)^2)
  have hg := (hasSum_geometric_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (gt hb))).mul_left C
  apply le_trans (hasSum_le _ hh hg)
  · unfold C
    apply le_trans (mul_le_mul_of_nonneg_left (geometric_two hb) (by positivity :
      0 ≤ 4 / (b:ℝ)^((n+1)^2)))
    exact le_of_eq (by ring)
  intro k
  let x := (b:ℝ)^(k+n+1)
  have hx : 0 < x := by unfold x; positivity
  obtain ⟨h1,h2⟩ := nb hb (show n ≤ k+n by omega)
  obtain ⟨hf,hf'⟩ := fb hb (big hb (k+n)) n
  change 0 < N b n x at h1
  change N b n x ≤ x^n at h2
  change 0 < F b n x at hf
  change F b n x ≤ 2 / x^(n+1) at hf'
  calc
    _ = x * N b n x * (F b n x)^2 := by
      unfold x term F Q
      rw [div_pow]
      ring
    _ ≤ x * x^n * (2 / x^(n+1))^2 := by gcongr
    _ = 4 / x^(n+1) := by rw [pow_succ x]; field_simp; ring
    _ ≤ C * ((b:ℝ)⁻¹)^k := by
      unfold C x
      rw [←pow_mul,inv_pow,←div_eq_mul_inv,←div_mul_eq_div_div,←pow_add]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact pow_le_pow_right₀ (gt hb).le (by nlinarith)

theorem paired_bound (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    0 < form b n ∧ form b n < 8 / (b:ℝ)^(2*n+1) := by
  have hp := bp hb
  have hp' := pp hb n
  have ha : 0 < auxSum b n := by
    rw [←(term_tail hb n).tsum_eq]
    exact (term_tail hb n).summable.tsum_pos (by
      intro k
      have h := (nb hb (show n ≤ k+n by omega)).1
      unfold term
      positivity) 0 (by
        have h := (nb hb (show n ≤ 0+n by omega)).1
        have hq : Q b n ((b:ℝ)^(0+n+1)) ≠ 0 := by
          intro hzero
          have h := (fb hb (big hb (0+n)) n).1
          change 0 < P b n / Q b n ((b:ℝ)^(0+n+1)) at h
          rw [hzero,div_zero] at h
          exact (lt_irrefl _ h)
        unfold term
        positivity)
  unfold form
  refine ⟨by positivity,?_⟩
  calc
    _ = (b:ℝ)^(U n) * P b n * (P b n^2 * auxSum b n) := by ring
    _ < (b:ℝ)^(U n) * (b:ℝ)^(T n) * (P b n^2 * auxSum b n) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (P_strict hb hn) (by positivity)) (by positivity)
    _ ≤ (b:ℝ)^(U n) * (b:ℝ)^(T n) * (8 / (b:ℝ)^((n+1)^2)) :=
      mul_le_mul_of_nonneg_left (paired_estimate hb n) (by positivity)
    _ = _ := by
      rw [←pow_add,ut,show (n+1)^2=n*n+(2*n+1) by ring,pow_add _ (n*n)]
      field_simp


/-- Rationality makes every cleared linear form integral after multiplication
by a single fixed positive integer. -/
lemma denom_form {v : ℕ} (hv : Z ((v:ℝ)*S b)) {x : ℝ} (hx : Linear b x) :
    Z ((v:ℝ)*x) := by
  obtain ⟨a,d,rfl⟩ := hx
  have ha : Z (a:ℝ) := ⟨a,rfl⟩
  have hd : Z (d:ℝ) := ⟨d,rfl⟩
  convert (ha.mul hv).add ((zn v).mul hd) using 1
  ring

theorem conclusion (hb : 2 ≤ b)
    (size : ∀ n : ℕ, 1 ≤ n → 0 < form b n ∧ form b n < 8 / (b:ℝ)^(2*n+1)) :
    Irrational (S b) := by
  rintro ⟨q,hq⟩
  have hv : Z ((q.den:ℝ)*S b) := by
    refine ⟨q.num, ?_⟩
    rw [←hq,Rat.cast_def,mul_div_cancel₀ _ (by exact_mod_cast q.den_pos.ne')]
  have hp : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (gt hb)).eventually
    (eventually_gt_atTop ((q.den:ℝ)*8))).exists
  let n := k+1
  have hbig : (q.den:ℝ)*8 < (b:ℝ)^(2*n+1) :=
    lt_of_lt_of_le hk (pow_le_pow_right₀ (gt hb).le (by unfold n; omega : k ≤ 2*n+1))
  obtain ⟨a,ha⟩ := denom_form hv (form_linear hb n)
  obtain ⟨hpos,hs⟩ := size n (by unfold n;omega)
  have ha' : (0:ℝ) < a := ha ▸ mul_pos hp hpos
  have hi : (0:ℤ) < a := by exact_mod_cast ha'
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast (show (1:ℤ) ≤ a by omega)
  have hl : (q.den:ℝ)*form b n < 1 := by
    apply lt_trans (mul_lt_mul_of_pos_left hs hp)
    rw [←mul_div_assoc,div_lt_iff₀ (pow_pos (bp hb) _),one_mul]
    exact hbig
  rw [ha] at hl
  exact h1.not_gt hl

/-- Both complete arguments terminate at the same mathematical statement.
The first uses the earlier product bound. The second pairs factors. -/
theorem product_theorem (b : ℕ) (hb : 2 ≤ b) :
    ∃ x : ℝ, HasSum (fun m : ℕ => ((∑ d ∈ m.divisors, d : ℕ) : ℝ) / (b : ℝ)^m) x ∧
      HasSum (fun k : ℕ => (b : ℝ)^(k+1)/((b : ℝ)^(k+1)-1)^2) x ∧ Irrational x :=
  ⟨S b,lambert hb,(sw hb).hasSum,conclusion hb (fun _ hn => product_bound hb hn)⟩

theorem paired_theorem (b : ℕ) (hb : 2 ≤ b) :
    ∃ x : ℝ, HasSum (fun m : ℕ => ((∑ d ∈ m.divisors, d : ℕ) : ℝ) / (b : ℝ)^m) x ∧
      HasSum (fun k : ℕ => (b : ℝ)^(k+1)/((b : ℝ)^(k+1)-1)^2) x ∧ Irrational x :=
  ⟨S b,lambert hb,(sw hb).hasSum,conclusion hb (fun _ hn => paired_bound hb hn)⟩

/-- Main result in the manuscript, including both convergent series. -/
theorem paper_theorem (b : ℕ) (hb : 2 ≤ b) :
    ∃ x : ℝ, HasSum (fun m : ℕ => ((∑ d ∈ m.divisors, d : ℕ) : ℝ) / (b : ℝ)^m) x ∧
      HasSum (fun k : ℕ => (b : ℝ)^(k+1)/((b : ℝ)^(k+1)-1)^2) x ∧ Irrational x :=
  paired_theorem b hb

theorem erdos250 : Irrational (∑' m : ℕ, ((∑ d ∈ m.divisors, d : ℕ) : ℝ) / (2:ℝ)^m) := by
  obtain ⟨x,h,_,hi⟩ := paper_theorem 2 le_rfl
  rw [← h.tsum_eq] at hi
  simpa using hi


end E250

#check E250.paper_theorem
#check E250.paired_theorem
#check E250.erdos250

#print axioms E250.lambert
#print axioms E250.qBin_rec
#print axioms E250.qBin_int
#print axioms E250.pole_product
#print axioms E250.eval_B
#print axioms E250.eval_A
#print axioms E250.interpolate
#print axioms E250.partial_A_poles
#print axioms E250.partial_B_poles
#print axioms E250.diagonal
#print axioms E250.off_diagonal
#print axioms E250.product_formula
#print axioms E250.ordered_clear
#print axioms E250.form_linear
#print axioms E250.denom_product
#print axioms E250.aux_estimate
#print axioms E250.product_bound
#print axioms E250.paired_estimate
#print axioms E250.paired_bound
#print axioms E250.product_theorem
#print axioms E250.paper_theorem
#print axioms E250.paired_theorem
#print axioms E250.erdos250

/-- Problem 250 in the form used by Formal Conjectures, with Mathlib's
divisor function and any real sum of the series. -/
theorem E250.formal_250 :
    ∀ x : ℝ, HasSum (fun n : ℕ => ArithmeticFunction.sigma 1 n / (2 : ℝ)^n) x → Irrational x := by
  intro x hx
  rw [← hx.tsum_eq]
  simpa only [ArithmeticFunction.sigma_one_apply] using E250.erdos250

#check E250.formal_250
#print axioms E250.formal_250
