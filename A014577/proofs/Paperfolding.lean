import Std

/-!
# Finite Hamming spectra and sharp phase recovery in the regular paperfolding word
Qixin Miao. OEIS A014577. Reconstructed edition, December 2026.
OpenAI Codex assisted with the original derivation and this independent implementation.
The zero-based recurrence follows the OEIS entry. The binary turn sequence is also
used for a different problem in Open Math Agents PR 35991.
-/
namespace Paperfold
set_option autoImplicit false

def a (n : Nat) : Nat :=
  if n % 4 = 0 then 1 else if n % 4 = 2 then 0 else a (n / 2)
termination_by n
decreasing_by omega

theorem bit (n : Nat) : a n ≤ 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [a]
    split
    · omega
    split
    · omega
    exact ih (n/2) (by omega)

theorem odd (n : Nat) : a (2*n+1) = a n := by
  rw [a, if_neg (by omega), if_neg (by omega), show (2*n+1)/2 = n by omega]

theorem even_bit (n : Nat) : a (2*n) = 1 - n%2 := by
  rw [a]
  split
  · omega
  rw [if_pos (by omega)]
  omega

def mismatch (x y : Nat) := if x = y then 0 else 1

def weight (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => weight x n + a (x+n)

def dist (x y : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => dist x y n + mismatch (a (x+n)) (a (y+n))

theorem dist_comm (x y n : Nat) : dist x y n = dist y x n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [dist,ih,mismatch,eq_comm]

theorem w_bound (x n : Nat) : weight x n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => rw [weight]; have := bit (x+n); omega

theorem d_bound (x y n : Nat) : dist x y n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => rw [dist,mismatch]; split <;> omega

theorem w_cat (x n b : Nat) :
    weight x (n+b) = weight x n + weight (x+n) b := by
  induction b with
  | zero => simp [weight]
  | succ b ih => rw [← Nat.add_assoc,weight,ih,weight,Nat.add_assoc,Nat.add_assoc x]

theorem d_cat (x y n b : Nat) :
    dist x y (n+b) = dist x y n + dist (x+n) (y+n) b := by
  induction b with
  | zero => simp [dist]
  | succ b ih =>
    rw [← Nat.add_assoc,dist,ih,dist,Nat.add_assoc,Nat.add_assoc x,Nat.add_assoc y]

theorem w_four (x : Nat) : weight x 4 = 1 + weight (x/2) 2 := by
  have ev (n : Nat) : a (2*n+2) = 1 - (n+1)%2 := by
    rw [show 2*n+2=2*(n+1) by omega,even_bit]
  have od (n : Nat) : a (2*n+3) = a (n+1) := by
    rw [show 2*n+3=2*(n+1)+1 by omega,odd]
  let n := x/2
  have p : x=2*n ∨ x=2*n+1 := by unfold n; omega
  rcases p with p|p
  · rw [p,show 2*n/2=n by omega]
    simp only [weight,Nat.add_zero,even_bit,odd,ev,od]
    omega
  · rw [p,show (2*n+1)/2=n by omega]
    simp only [weight,Nat.add_zero,← Nat.add_assoc,odd,
      show 2*n+1+1=2*n+2 by omega, show 2*n+1+2=2*n+3 by omega,
      show 2*n+1+3=2*(n+2) by omega,ev,od,even_bit]
    omega

theorem halve_weight (x n : Nat) : weight x (4*n) = n + weight (x/2) (2*n) := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [Nat.mul_succ,w_cat,ih,w_four,Nat.mul_succ,w_cat (x/2) (2*n),
      show (x+4*n)/2=x/2+2*n by omega]
    omega

theorem two_steps (x y : Nat) (h : x%2 = y%2) :
    dist x y 2 = (if x%4 = y%4 then 0 else 1) + mismatch (a (x/2)) (a (y/2)) := by
  have alt (x y : Nat) : mismatch (1-x%2) (1-y%2) = (if x%2=y%2 then 0 else 1) := by
    unfold mismatch; split <;> split <;> omega
  have aux (u v : Nat) :
      dist (2*u) (2*v) 2 = (if u%2=v%2 then 0 else 1) + mismatch (a u) (a v) ∧
      dist (2*u+1) (2*v+1) 2 = (if u%2=v%2 then 0 else 1) + mismatch (a u) (a v) := by
    simp only [dist,Nat.add_zero,Nat.zero_add,odd,even_bit,alt,
      show 2*u+1+1=2*(u+1) by omega, show 2*v+1+1=2*(v+1) by omega]
    have e : (u+1)%2 = (v+1)%2 ↔ u%2 = v%2 := by omega
    simp only [e,Nat.add_comm,and_self]
  have b := aux (x/2) (y/2)
  by_cases e : x%2=0
  · rw [show 2*(x/2)=x by omega,show 2*(y/2)=y by omega] at b
    split <;> split at b <;> omega
  · rw [show 2*(x/2)+1=x by omega,show 2*(y/2)+1=y by omega] at b
    split <;> split at b <;> omega

theorem halve_dist (x y n : Nat) (h : x%2 = y%2) :
    dist x y (2*n) = (if x%4=y%4 then 0 else n) + dist (x/2) (y/2) n := by
  induction n with
  | zero => simp [dist]
  | succ n ih =>
    rw [Nat.mul_succ,d_cat,ih,two_steps _ _ (by omega),dist,
      show (x+2*n)/2=x/2+n by omega,show (y+2*n)/2=y/2+n by omega]
    split <;> split <;> omega

/- Eight-symbol comparisons at the four opposite-parity alignments. -/
theorem mm0 (u : Nat) (h : u ≤ 1) : mismatch 0 u = u := by
  unfold mismatch; split <;> omega
theorem mm1 (u : Nat) (h : u ≤ 1) : mismatch 1 u = 1-u := by
  unfold mismatch; split <;> omega
theorem mm0' (u : Nat) (h : u ≤ 1) : mismatch u 0 = u := by
  unfold mismatch; split <;> omega
theorem mm1' (u : Nat) (h : u ≤ 1) : mismatch u 1 = 1-u := by
  unfold mismatch; split <;> omega

-- The values in each eight-position block follow from the recurrence.
private theorem sym0 (u : Nat) : a (4*u) = 1 := by
  rw [a]; split <;> first | omega | (split <;> omega)
private theorem sym1 (u : Nat) : a (4*u+1) = 1-u%2 := by
  rw [show 4*u+1=2*(2*u+0)+1 by omega,odd,show (2*u+0)=2*(u+0) by omega,even_bit]; omega
private theorem sym2 (u : Nat) : a (4*u+2) = 0 := by
  rw [a]; split <;> first | omega | (split <;> omega)
private theorem sym3 (u : Nat) : a (4*u+3) = a u := by
  rw [show 4*u+3=2*(2*u+1)+1 by omega,odd,show (2*u+1)=2*(u+0)+1 by omega,odd]; rfl
private theorem sym4 (u : Nat) : a (4*u+4) = 1 := by
  rw [a]; split <;> first | omega | (split <;> omega)
private theorem sym5 (u : Nat) : a (4*u+5) = u%2 := by
  rw [show 4*u+5=2*(2*u+2)+1 by omega,odd,show (2*u+2)=2*(u+1) by omega,even_bit]; omega
private theorem sym6 (u : Nat) : a (4*u+6) = 0 := by
  rw [a]; split <;> first | omega | (split <;> omega)
private theorem sym7 (u : Nat) : a (4*u+7) = a (u+1) := by
  rw [show 4*u+7=2*(2*u+3)+1 by omega,odd,show (2*u+3)=2*(u+1)+1 by omega,odd]
private theorem sym8 (u : Nat) : a (4*u+8) = 1 := by
  rw [a]; split <;> first | omega | (split <;> omega)
private theorem sym9 (u : Nat) : a (4*u+9) = 1-u%2 := by
  rw [show 4*u+9=2*(2*u+4)+1 by omega,odd,show (2*u+4)=2*(u+2) by omega,even_bit]; omega
private theorem sym10 (u : Nat) : a (4*u+10) = 0 := by
  rw [a]; split <;> first | omega | (split <;> omega)

private theorem block01 (u v : Nat) :
    dist (4*u) (4*v+1) 8 + weight u 2 = 4 + weight v 2 := by
  simp only [dist,weight,Nat.add_zero,Nat.zero_add,Nat.add_assoc,
    sym0,sym1,sym2,sym3,sym4,sym5,sym6,sym7,sym8]
  have b1 := bit u
  have b2 := bit v
  have b3 := bit (u+1)
  have b4 := bit (v+1)
  simp (disch := omega) only [mm0,mm1,mm0',mm1']
  omega

theorem strip01 (u v m : Nat) :
    dist (4*u) (4*v+1) (8*m) + weight u (2*m) = 4*m + weight v (2*m) := by
  induction m with
  | zero => simp [dist,weight]
  | succ m ih =>
    rw [Nat.mul_succ,Nat.mul_succ 2,d_cat,w_cat u,w_cat v]
    have b := block01 (u+2*m) (v+2*m)
    rw [show (4*u)+8*m=(4*(u+2*m)) by omega,
        show (4*v+1)+8*m=(4*(v+2*m)+1) by omega]
    omega

private theorem block03 (u v : Nat) :
    dist (4*u) (4*v+3) 8 + weight v 2 = 4 + weight u 2 := by
  simp only [dist,weight,Nat.add_zero,Nat.zero_add,Nat.add_assoc,
    sym0,sym1,sym2,sym3,sym4,sym5,sym6,sym7,sym8,sym9,sym10]
  have b1 := bit u
  have b2 := bit v
  have b3 := bit (u+1)
  have b4 := bit (v+1)
  simp (disch := omega) only [mm0,mm1,mm0',mm1']
  omega

theorem strip03 (u v m : Nat) :
    dist (4*u) (4*v+3) (8*m) + weight v (2*m) = 4*m + weight u (2*m) := by
  induction m with
  | zero => simp [dist,weight]
  | succ m ih =>
    rw [Nat.mul_succ,Nat.mul_succ 2,d_cat,w_cat v,w_cat u]
    have b := block03 (u+2*m) (v+2*m)
    rw [show (4*u)+8*m=(4*(u+2*m)) by omega,
        show (4*v+3)+8*m=(4*(v+2*m)+3) by omega]
    omega

private theorem block21 (u v : Nat) :
    dist (4*u+2) (4*v+1) 8 + weight v 2 = 4 + weight u 2 := by
  simp only [dist,weight,Nat.add_zero,Nat.zero_add,Nat.add_assoc,
    sym1,sym2,sym3,sym4,sym5,sym6,sym7,sym8,sym9]
  have b1 := bit u
  have b2 := bit v
  have b3 := bit (u+1)
  have b4 := bit (v+1)
  simp (disch := omega) only [mm0,mm1,mm0',mm1']
  omega

theorem strip21 (u v m : Nat) :
    dist (4*u+2) (4*v+1) (8*m) + weight v (2*m) = 4*m + weight u (2*m) := by
  induction m with
  | zero => simp [dist,weight]
  | succ m ih =>
    rw [Nat.mul_succ,Nat.mul_succ 2,d_cat,w_cat v,w_cat u]
    have b := block21 (u+2*m) (v+2*m)
    rw [show (4*u+2)+8*m=(4*(u+2*m)+2) by omega,
        show (4*v+1)+8*m=(4*(v+2*m)+1) by omega]
    omega

private theorem block23 (u v : Nat) :
    dist (4*u+2) (4*v+3) 8 + weight u 2 = 4 + weight v 2 := by
  simp only [dist,weight,Nat.add_zero,Nat.zero_add,Nat.add_assoc,
    sym2,sym3,sym4,sym5,sym6,sym7,sym8,sym9,sym10]
  have b1 := bit u
  have b2 := bit v
  have b3 := bit (u+1)
  have b4 := bit (v+1)
  simp (disch := omega) only [mm0,mm1,mm0',mm1']
  omega

theorem strip23 (u v m : Nat) :
    dist (4*u+2) (4*v+3) (8*m) + weight u (2*m) = 4*m + weight v (2*m) := by
  induction m with
  | zero => simp [dist,weight]
  | succ m ih =>
    rw [Nat.mul_succ,Nat.mul_succ 2,d_cat,w_cat u,w_cat v]
    have b := block23 (u+2*m) (v+2*m)
    rw [show (4*u+2)+8*m=(4*(u+2*m)+2) by omega,
        show (4*v+3)+8*m=(4*(v+2*m)+3) by omega]
    omega

/-- Maximum weight difference. The witness in the second conjunct attains it. -/
def Width (n w : Nat) : Prop :=
  (∀ x y, weight x n ≤ weight y n + w) ∧ ∃ x y, weight x n = weight y n + w

theorem width_exists (n : Nat) : ∃ w, Width n w := by
  have aux (b : Nat) (h : ∀ x y, weight x n ≤ weight y n + b) : ∃ w, Width n w := by
    induction b with
    | zero => exact ⟨0,h,0,0,rfl⟩
    | succ b ih =>
      by_cases m : ∃ x y, weight x n = weight y n + (b+1)
      · exact ⟨_,h,m⟩
      apply ih
      intro x y
      have f : weight x n ≠ weight y n + (b+1) := fun t => m ⟨x,y,t⟩
      have := h x y
      omega
  exact aux n (fun x y => by have := w_bound x n; omega)

theorem width_bound {n w : Nat} (h : Width n w) : w ≤ n := by
  obtain ⟨x,y,t⟩ := h.2
  have := w_bound x n
  omega

theorem width_unique {n w v : Nat} (h : Width n w) (g : Width n v) : w = v := by
  obtain ⟨x,y,t⟩ := h.2
  obtain ⟨u,z,p⟩ := g.2
  have := g.1 x y
  have := h.1 u z
  omega

theorem width_scale {n w : Nat} (h : Width (2*n) w) : Width (4*n) w := by
  constructor
  · intro x y
    rw [halve_weight,halve_weight]
    have := h.1 (x/2) (y/2)
    omega
  · obtain ⟨x,y,t⟩ := h.2
    refine ⟨2*x,2*y,?_⟩
    rw [halve_weight,halve_weight,show 2*x/2=x by omega,show 2*y/2=y by omega]
    omega

theorem width_scaled {m w : Nat} (h : Width (2*m) w) (s : Nat) :
    Width (2*(2^s*m)) w := by
  induction s with
  | zero => simpa using h
  | succ s ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^s),Nat.mul_assoc,← Nat.mul_assoc 2 2]
    exact width_scale ih

theorem width_short {m w : Nat} (h : Width (2*m) w) (hm : 2 ≤ m) : w+2 ≤ 2*m := by
  obtain ⟨x,y,t⟩ := h.2
  have lim (z : Nat) : 1 ≤ weight z (2*m) ∧ weight z (2*m)+1 ≤ 2*m := by
    have p := w_cat z 4 (2*m-4)
    rw [show 4+(2*m-4)=2*m by omega,w_four] at p
    have := w_bound (z/2) 2
    have := w_bound (z+4) (2*m-4)
    omega
  have := lim x
  have := lim y
  omega

theorem width_two : Width 2 2 := by
  refine ⟨fun x y => by have := w_bound x 2; omega,0,5,?_⟩
  simp [weight,a]

theorem slide (x n : Nat) :
    weight x n ≤ weight (x+1) n+1 ∧ weight (x+1) n ≤ weight x n+1 := by
  have t := w_cat x 1 n
  rw [Nat.add_comm 1 n, weight] at t
  simp only [weight,Nat.add_zero,Nat.zero_add] at t
  have := bit x
  have := bit (x+n)
  omega

theorem intermediate (x n b k : Nat)
    (h : (weight x n ≤ b ∧ b ≤ weight (x+k) n) ∨
         (weight (x+k) n ≤ b ∧ b ≤ weight x n)) : ∃ z, weight z n = b := by
  induction k with
  | zero => rw [Nat.add_zero] at h; exact ⟨x,by omega⟩
  | succ k ih =>
    by_cases t : weight (x+(k+1)) n = b
    · exact ⟨_,t⟩
    have u := slide (x+k) n
    rw [Nat.add_assoc] at u
    apply ih
    omega

theorem realize_diff {n w : Nat} (hw : Width n w) (j : Nat) (hj : j ≤ w) :
    ∃ x y, weight x n = weight y n + j := by
  obtain ⟨x,y,t⟩ := hw.2
  suffices g : ∃ z, weight z n = weight y n+j by
    obtain ⟨z,g⟩ := g
    exact ⟨z,y,g⟩
  by_cases h : x ≤ y
  · apply intermediate x n _ (y-x)
    rw [show x+(y-x)=y by omega]
    omega
  · apply intermediate y n _ (x-y)
    rw [show y+(x-y)=x by omega]
    omega

def Band (c w d : Nat) : Prop := d ≤ c+w ∧ c ≤ d+w

theorem offset_iff {n w : Nat} (h : Width n w) (c d : Nat) :
    (∃ x y, d + weight x n = c + weight y n) ↔ Band c w d := by
  unfold Band
  constructor
  · rintro ⟨x,y,e⟩
    have := h.1 x y
    have := h.1 y x
    omega
  · intro p
    by_cases t : d ≤ c
    · obtain ⟨x,y,e⟩ := realize_diff h (c-d) (by omega)
      exact ⟨x,y,by omega⟩
    · obtain ⟨x,y,e⟩ := realize_diff h (d-c) (by omega)
      exact ⟨y,x,by omega⟩

def Same (k x y : Nat) : Prop := x % (2^k) = y % (2^k)
def Layer (r x y : Nat) : Prop := Same r x y ∧ ¬ Same (r+1) x y
def Hit (r n d : Nat) : Prop := ∃ x y, Layer r x y ∧ dist x y n = d

theorem same_succ (k x y : Nat) :
    Same (k+1) x y ↔ x%2=y%2 ∧ Same k (x/2) (y/2) := by
  unfold Same
  rw [Nat.pow_succ,Nat.mul_comm (2^k),Nat.mod_mul,Nat.mod_mul (x:=y)]
  omega

theorem layer_zero (x y : Nat) : Layer 0 x y ↔ x%2 ≠ y%2 := by
  simp [Layer,Same,Nat.mod_one]

theorem layer_succ (r x y : Nat) :
    Layer (r+1) x y ↔ x%2=y%2 ∧ Layer r (x/2) (y/2) := by
  unfold Layer
  rw [same_succ r x,same_succ (r+1) x]
  by_cases p : x%2=y%2 <;> simp [p]

theorem layer_one (x y : Nat) : Layer 1 x y ↔ x%2=y%2 ∧ x%4 ≠ y%4 := by
  rfl

theorem odd_offset (x y m : Nat) (h : x%2 ≠ y%2) :
    ∃ u v, dist x y (8*m) + weight u (2*m) = 4*m + weight v (2*m) := by
  have aux (a b : Nat) (pa : a%2=0) (pb : b%2=1) :
      ∃ u v, dist a b (8*m) + weight u (2*m) = 4*m + weight v (2*m) := by
    let u := a/4
    let v := b/4
    have p : a=4*u ∨ a=4*u+2 := by unfold u; omega
    have q : b=4*v+1 ∨ b=4*v+3 := by unfold v; omega
    rcases p with p|p <;> rcases q with q|q <;> rw [p,q]
    · exact ⟨_,_,strip01 u v m⟩
    · exact ⟨_,_,strip03 u v m⟩
    · exact ⟨_,_,strip21 u v m⟩
    · exact ⟨_,_,strip23 u v m⟩
  by_cases t : x%2=0
  · exact aux x y t (by omega)
  rw [dist_comm]
  exact aux y x (by omega) (by omega)

theorem odd_spectrum {m w : Nat} (h : Width (2*m) w) (d : Nat) :
    Hit 0 (8*m) d ↔ Band (4*m) w d := by
  rw [← offset_iff h]
  constructor
  · rintro ⟨x,y,p,rfl⟩
    exact odd_offset x y m ((layer_zero x y).mp p)
  · rintro ⟨u,v,t⟩
    exact ⟨4*u,4*v+1,(layer_zero _ _).mpr (by omega),by have := strip01 u v m; omega⟩

theorem first_spectrum {m w : Nat} (h : Width (2*m) w) (d : Nat) :
    Hit 1 (16*m) d ↔ Band (12*m) w d := by
  rw [show 16*m = 2*(8*m) by omega]
  constructor
  · rintro ⟨x,y,p,rfl⟩
    obtain ⟨hp,hq⟩ := (layer_one x y).mp p
    have s := (layer_succ 0 x y).mp p
    have b := (odd_spectrum h _).mp ⟨_,_,s.2,rfl⟩
    rw [halve_dist _ _ _ hp, if_neg hq]
    unfold Band at *
    omega
  · intro b
    have hb := width_bound h
    have g : Band (4*m) w (d-8*m) := by unfold Band at *; omega
    obtain ⟨x,y,p,hp⟩ := (odd_spectrum h _).mpr g
    have q : Layer 1 (2*x) (2*y) :=
      (layer_succ 0 _ _).mpr ⟨by omega,by simpa using p⟩
    obtain ⟨e,f⟩ := (layer_one _ _).mp q
    refine ⟨_,_,q,?_⟩
    rw [halve_dist _ _ _ e, if_neg f, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
        Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    unfold Band at b
    omega

theorem hit_step (r n d : Nat) : Hit (r+2) (2*n) d ↔ Hit (r+1) n d := by
  have aux (x y : Nat) (p : Layer (r+2) x y) : dist x y (2*n) = dist (x/2) (y/2) n := by
    obtain ⟨a,b⟩ := (layer_succ (r+1) x y).mp p
    have c := ((layer_succ r _ _).mp b).1
    rw [halve_dist _ _ _ a, if_pos (by omega), Nat.zero_add]
  constructor
  · rintro ⟨x,y,p,rfl⟩
    exact ⟨_,_,((layer_succ _ _ _).mp p).2,(aux x y p).symm⟩
  · rintro ⟨x,y,p,rfl⟩
    have q : Layer (r+2) (2*x) (2*y) :=
      (layer_succ _ _ _).mpr ⟨by omega,by simpa using p⟩
    exact ⟨_,_,q,by simpa using aux _ _ q⟩

theorem even_spectrum {m w : Nat} (h : Width (2*m) w) (r d : Nat) :
    Hit (r+1) (2^r*(16*m)) d ↔ Band (12*m) w d := by
  induction r with
  | zero => simpa using first_spectrum h d
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^r), Nat.mul_assoc, hit_step]
    exact ih

theorem common_radius {m w : Nat} (h : Width (2*m) w) (r s d : Nat) :
    Hit (r+1) (2^(r+s)*(16*m)) d ↔ Band (2^s*(12*m)) w d := by
  have eq (k : Nat) : 2^s*(k*m) = k*(2^s*m) := Nat.mul_left_comm ..
  rw [Nat.pow_add,Nat.mul_assoc,eq 16,eq 12]
  exact even_spectrum (width_scaled h s) r d

def center (k m r : Nat) := if r=0 then 2^(k+1)*m else 2^(k-r-1)*(12*m)

theorem finite_spectrum {k m r w : Nat} (hk : 3 ≤ k) (_hm : 0 < m)
    (hr : r < k) (h : Width (2*m) w) (d : Nat) :
    Hit r (2^(k+2)*m) d ↔ Band (center k m r) w d := by
  cases r with
  | zero =>
    obtain ⟨t, ht⟩ : ∃ t, k=t+1 := ⟨k-1, by omega⟩
    subst k
    have e := odd_spectrum (width_scaled h t) d
    unfold center
    rw [if_pos rfl, show t+1+2 = t+3 by omega, Nat.pow_add 2 t 3,
        show t+1+1 = t+2 by omega, Nat.pow_add 2 t 2]
    rw [Nat.mul_comm (2^t) (2^3), Nat.mul_assoc, Nat.mul_comm (2^t) (2^2), Nat.mul_assoc (2^2)]
    exact e
  | succ i =>
    obtain ⟨t, ht⟩ : ∃ t, k=i+t+2 := ⟨k-i-2, by omega⟩
    subst k
    unfold center
    rw [if_neg (by omega), show i+t+2-(i+1)-1=t by omega,
        show i+t+2+2 = i+t+4 by omega, Nat.pow_add 2 (i+t) 4, Nat.mul_assoc]
    exact common_radius h i t d

def size (s m : Nat) := 32*(2^s*m)
theorem size_succ (s m : Nat) : size (s+1) m = 2*size s m := by
  unfold size
  rw [Nat.pow_succ, Nat.mul_comm (2^s), Nat.mul_assoc, Nat.mul_left_comm 32]

theorem basefacts {m w : Nat} (hw : Width (2*m) w) (x y : Nat) :
    let d := dist x y (32*m)
    (x%2≠y%2 → Band (16*m) w d) ∧
    (x%2=y%2 → x%4≠y%4 → Band (24*m) w d) ∧
    (x%4=y%4 → x%8≠y%8 → Band (12*m) w d) ∧
    (x%8=y%8 → d≤8*m) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    have e := odd_spectrum (width_scaled hw 2) (dist x y (32*m))
    rw [show 8*(2^2*m) = 32*m by omega, show 4*(2^2*m) = 16*m by omega] at e
    exact e.mp ⟨x,y,(layer_zero _ _).mpr h,rfl⟩
  · intro h j
    have e := first_spectrum (width_scaled hw 1) (dist x y (32*m))
    rw [show 16*(2^1*m) = 32*m by omega, show 12*(2^1*m) = 24*m by omega] at e
    exact e.mp ⟨x,y,(layer_one _ _).mpr ⟨h,j⟩,rfl⟩
  · intro h j
    have e := even_spectrum hw 1 (dist x y (32*m))
    rw [show 2^1*(16*m) = 32*m by omega] at e
    exact e.mp ⟨x,y,⟨h,j⟩,rfl⟩
  · intro h
    rw [show 32*m = 2*(16*m) by omega, halve_dist x y _ (by omega),
        if_pos (by omega), Nat.zero_add, show 16*m = 2*(8*m) by omega,
        halve_dist _ _ _ (by omega), if_pos (by omega), Nat.zero_add]
    exact d_bound ..

theorem scaled_ge (s m : Nat) : m ≤ 2^s*m :=
  Nat.le_mul_of_pos_left m (Nat.pow_pos (by decide))

theorem separation {m w : Nat} (hw : Width (2*m) w) (s x y : Nat) :
    (Same (s+3) x y → dist x y (size s m) ≤ 8*m) ∧
    (¬Same (s+3) x y → 12*m ≤ dist x y (size s m)+w) := by
  induction s generalizing x y with
  | zero =>
    simp only [size, Nat.pow_zero, Nat.one_mul]
    change (x%8=y%8 → dist x y (32*m) ≤ 8*m) ∧
      (¬ x%8=y%8 → 12*m ≤ dist x y (32*m)+w)
    obtain ⟨a,b,c,d⟩ := basefacts hw x y
    refine ⟨d,?_⟩
    unfold Band at *
    omega
  | succ s ih =>
    rw [same_succ (s+3)]
    by_cases h : x%4=y%4
    · rw [size_succ, halve_dist x y _ (by omega), if_pos h, Nat.zero_add,
          and_iff_right (show x%2=y%2 by omega)]
      exact ih _ _
    · have h' : x/2%2 ≠ y/2%2 ∨ x%2 ≠ y%2 := by omega
      rw [same_succ (s+2)]
      obtain ⟨a,b,_,_⟩ := basefacts (width_scaled hw (s+1)) x y
      have := scaled_ge (s+1) m
      unfold Band at *
      unfold size
      omega

theorem attain {m w : Nat} (hw : Width (2*m) w) (s : Nat) :
    Hit (s+2) (size s m) (12*m-w) := by
  have eq : size s m = 2^(s+1)*(16*m) := by
    unfold size
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm 32]
    rw [show 2*(16*m) = 32*m by omega]
  rw [eq, even_spectrum hw (s+1)]
  unfold Band
  omega

theorem same_iff_small {m w : Nat} (hm : 0 < m) (hw : Width (2*m) w) (s x y : Nat) :
    Same (s+3) x y ↔ dist x y (size s m) ≤ 8*m := by
  obtain ⟨h,g⟩ := separation hw s x y
  have := width_bound hw
  exact ⟨h,by intro j; apply Classical.byContradiction; intro e; have := g e; omega⟩

def depth : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k+1, x, y => if x%2=y%2 then depth k (x/2) (y/2)+1 else 0

theorem depth_three (x y : Nat) : depth 3 x y =
    if x%2 ≠ y%2 then 0 else if x%4 ≠ y%4 then 1 else if x%8 ≠ y%8 then 2 else 3 := by
  simp only [depth]
  repeat' first | omega | split

def decode (m d : Nat) : Nat → Nat
  | 0 => if d ≤ 8*m then 3 else if d ≤ 14*m then 2 else if d ≤ 18*m then 0 else 1
  | s+1 => if d ≤ 26*(2^s*m) then decode m d s + 1 else if d ≤ 36*(2^s*m) then 0 else 1

theorem decode_correct {m : Nat} (hm : 0 < m) (s x y : Nat)
    (except : s = 0 → m = 1 → dist x y (size s m) = 14 → x%2=y%2) :
    decode m (dist x y (size s m)) s = depth (s+3) x y := by
  obtain ⟨w,hw⟩ := width_exists (2*m)
  have bound := width_bound hw
  induction s generalizing x y with
  | zero =>
    simp only [size,Nat.pow_zero,Nat.one_mul] at *
    rw [decode,depth_three]
    obtain ⟨a,b,c,d⟩ := basefacts hw x y
    have j : 2 ≤ m → w+2 ≤ 2*m := width_short hw
    by_cases h : x%2 ≠ y%2
    · have p := a h
      unfold Band at p
      have exc : m = 1 → dist x y (32*m) ≠ 14 := fun r t => h (except trivial r t)
      rw [if_pos h, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    · rw [if_neg h]
      by_cases k : x%4 ≠ y%4
      · have p := b (by omega) k
        unfold Band at p
        rw [if_pos k, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      · rw [if_neg k]
        by_cases e : x%8 ≠ y%8
        · have p := c (by omega) e
          unfold Band at p
          rw [if_pos e, if_neg (by omega), if_pos (by omega)]
        · rw [if_neg e,if_pos (d (by omega))]
  | succ s ih =>
    let p := 2^s*m
    have ep : m ≤ p := scaled_ge s m
    have g : size (s+1) m = 32*(2*p) := by
      rw [size_succ]
      unfold size
      exact Nat.mul_left_comm 2 32 p
    obtain ⟨a,b,c,d⟩ := basefacts (width_scaled hw (s+1)) x y
    have f : 2^(s+1)*m = 2*p := by rw [Nat.pow_succ, Nat.mul_comm (2^s), Nat.mul_assoc]
    rw [f] at a b c d
    rw [decode,g,depth]
    change (if dist x y (32*(2*p)) ≤ 26*p then _
            else if dist x y (32*(2*p)) ≤ 36*p then _ else _) = _
    by_cases h : x%2=y%2
    · rw [if_pos h]
      by_cases k : x%4=y%4
      · have q : dist x y (32*(2*p)) ≤ 26*p := by
          unfold Band at c
          omega
        have half : x/2%2=y/2%2 := by omega
        rw [if_pos q,← g,size_succ,halve_dist _ _ _ h,if_pos k,Nat.zero_add]
        rw [ih _ _ (fun _ _ _ => half)]
      · have q := b h k
        unfold Band at q
        rw [if_neg (by omega), if_neg (by omega), depth, if_neg (by omega)]
    · have q := a h
      unfold Band at q
      rw [if_neg h, if_neg (by omega), if_pos (by omega)]

theorem example32 : dist 3 80 32 = 14 ∧ dist 4 80 32 = 14 ∧
    depth 3 3 80 = 0 ∧ depth 3 4 80 = 2 ∧ dist 12 80 32 = 10 := by
  decide +kernel

def Ambiguous (s m d : Nat) : Prop := ∃ x y u v,
    dist x y (size s m) = d ∧ dist u v (size s m) = d ∧
    depth (s+3) x y ≠ depth (s+3) u v

theorem collision_iff {m : Nat} (hm : 0 < m) (s d : Nat) :
    Ambiguous s m d ↔ s=0 ∧ m=1 ∧ d=14 := by
  constructor
  · rintro ⟨x,y,u,v,h,g,e⟩
    apply Classical.byContradiction
    intro b
    have p := decode_correct hm s x y (by intro i j k; exact False.elim (b ⟨i,j,h.symm.trans k⟩))
    have q := decode_correct hm s u v (by intro i j k; exact False.elim (b ⟨i,j,g.symm.trans k⟩))
    rw [h] at p
    rw [g] at q
    exact e (p.symm.trans q)
  · rintro ⟨rfl,rfl,rfl⟩
    obtain ⟨h,g,u,v,_⟩ := example32
    exact ⟨3,80,4,80,h,g,by change depth 3 3 80 ≠ depth 3 4 80; omega⟩

def errors (x : Nat) (z : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => errors x z n + mismatch (a (x+n)) (z n)

def Binary (z : Nat → Nat) := ∀ i, z i ≤ 1

theorem triangle (x y : Nat) (z : Nat → Nat) (n : Nat) :
    dist x y n ≤ errors x z n + errors y z n := by
  induction n with
  | zero => simp [errors,dist]
  | succ n ih =>
    rw [dist,errors,errors]
    unfold mismatch
    repeat' first | omega | split

def extend (z : Nat → Nat) (n b i : Nat) := if i < n then z i else b

theorem errors_extend (x n b : Nat) (z : Nat → Nat) :
    errors x (extend z n b) (n+1) = errors x z n + mismatch (a (x+n)) b := by
  have e (j : Nat) (g : j ≤ n) : errors x (extend z n b) j = errors x z j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [errors,errors,ih (by omega)]
      simp only [extend,if_pos (show j < n by omega)]
  rw [errors,e _ (by omega)]
  simp [extend]

theorem binary_extend {z : Nat → Nat} (h : Binary z) (n b : Nat) (hb : b ≤ 1) :
    Binary (extend z n b) := by
  intro i
  unfold extend
  split
  · exact h _
  · exact hb

theorem intersect_iff (x y n e f : Nat) :
    (∃ z, Binary z ∧ errors x z n ≤ e ∧ errors y z n ≤ f) ↔ dist x y n ≤ e+f := by
  constructor
  · rintro ⟨z,_,h,g⟩
    have := triangle x y z n
    omega
  · intro g
    induction n generalizing e f with
    | zero => exact ⟨fun _ => 0,fun _ => Nat.zero_le 1,Nat.zero_le _,Nat.zero_le _⟩
    | succ n ih =>
      rw [dist] at g
      unfold mismatch at g
      by_cases p : a (x+n) = a (y+n)
      · obtain ⟨z,b,h,j⟩ := ih e f (by omega)
        refine ⟨_,binary_extend b n _ (bit (x+n)),?_⟩
        rw [errors_extend,errors_extend,p]
        simp [mismatch,h,j]
      · rw [if_neg p] at g
        by_cases t : 0 < f
        · obtain ⟨z,b,h,j⟩ := ih e (f-1) (by omega)
          refine ⟨_,binary_extend b n _ (bit (x+n)),?_⟩
          rw [errors_extend,errors_extend]
          unfold mismatch
          rw [if_pos rfl,if_neg (Ne.symm p)]
          omega
        · obtain ⟨z,b,h,j⟩ := ih (e-1) f (by omega)
          refine ⟨_,binary_extend b n _ (bit (y+n)),?_⟩
          rw [errors_extend,errors_extend]
          unfold mismatch
          rw [if_neg p,if_pos rfl]
          omega

def Recoverable (k n e : Nat) : Prop := ∀ (x y : Nat) (z : Nat → Nat), Binary z →
    errors x z n ≤ e → errors y z n ≤ e → Same k x y

theorem phase_threshold {m w : Nat} (hm : 0 < m) (hw : Width (2*m) w) (s e : Nat) :
    Recoverable (s+3) (size s m) e ↔ 2*e+w < 12*m := by
  constructor
  · intro h
    obtain ⟨x,y,p,q⟩ := attain hw s
    have b : ¬dist x y (size s m) ≤ e+e := by
      intro g
      obtain ⟨z,i,j,k⟩ := (intersect_iff x y _ e e).mpr g
      exact p.2 (h x y z i j k)
    omega
  · intro h x y z _ g t
    have q := triangle x y z (size s m)
    rw [same_iff_small hm hw]
    have b := (separation hw s x y).2
    by_cases p : Same (s+3) x y
    · exact (separation hw s x y).1 p
    · have := b p
      omega

theorem dyadic_recovery (s t e : Nat) :
    Recoverable (s+3) (size s (2^t)) e ↔ e ≤ 6*2^t-2 := by
  have h : Width (2*(2^t)) 2 := by simpa using width_scaled (m:=1) width_two t
  have g : 0 < 2^t := Nat.pow_pos (by decide)
  rw [phase_threshold g h]
  omega

theorem one_cover (x : Nat) : ∃ y, y < 6 ∧ x%2=y%2 ∧ a x=a y := by
  have g := bit x
  by_cases p : x%2=0
  · by_cases q : a x=0
    · exact ⟨2,by decide,p,q.trans (by decide +kernel)⟩
    · exact ⟨0,by decide,p,(show a x = 1 by omega).trans (by decide +kernel)⟩
  · by_cases q : a x=0
    · exact ⟨5,by decide,by omega,q.trans (by decide +kernel)⟩
    · exact ⟨1,by decide,by omega,(show a x = 1 by omega).trans (by decide +kernel)⟩

theorem phase_cover (s x : Nat) : ∃ y, y < 6*2^s ∧ Same (s+1) x y ∧
    ∀ i, i < 2^s → a (x+i)=a (y+i) := by
  induction s generalizing x with
  | zero =>
    obtain ⟨y,h,g,t⟩ := one_cover x
    refine ⟨y,h,g,?_⟩
    intro i hi
    rw [show i=0 by omega]
    exact t
  | succ s ih =>
    obtain ⟨u,b,c,d⟩ := ih (x/2)
    let y := 2*u+x%2
    have hy : y/2=u := by unfold y; omega
    have p : x%2=y%2 := by unfold y; omega
    have q := ((same_succ s _ _).mp c).1
    have j : x%4=y%4 := by omega
    rw [Nat.pow_succ]
    refine ⟨y,by unfold y; omega,(same_succ _ _ _).mpr ⟨p,by rw [hy]; exact c⟩,?_⟩
    intro i hi
    conv => lhs; rw [a]
    conv => rhs; rw [a]
    rw [show (x+i)%4=(y+i)%4 by omega]
    split
    · rfl
    split
    · rfl
    have e := d (i/2) (by omega)
    rwa [show (x+i)/2=x/2+i/2 by omega, show (y+i)/2=u+i/2 by omega]

theorem length32_threshold (e : Nat) : Recoverable 3 32 e ↔ e ≤ 4 := by
  have h := dyadic_recovery 0 0 e
  exact h

end Paperfold

