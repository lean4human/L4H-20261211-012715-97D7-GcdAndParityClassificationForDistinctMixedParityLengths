import Target

open Real

theorem th_odd {a b c : ℕ} (mix : a % 2 ≠ b % 2 ∨ a % 2 ≠ c % 2) :
    Nat.gcd (Nat.gcd a b) c % 2 = 1 := by
  by_contra h
  have hd : 2 ∣ Nat.gcd (Nat.gcd a b) c := Nat.dvd_of_mod_eq_zero (by omega)
  rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff] at hd
  obtain ⟨⟨ha,hb⟩,hc⟩ := hd
  simp [Nat.mod_eq_zero_of_dvd ha, Nat.mod_eq_zero_of_dvd hb, Nat.mod_eq_zero_of_dvd hc] at mix

theorem th_not_all_even {r s n : ℕ} (hr : 0 < r) :
    let g := Nat.gcd (Nat.gcd r s) n
    ¬ (r / g % 2 = 0 ∧ s / g % 2 = 0 ∧ n / g % 2 = 0) := by
  intro g h
  have gh : g ∣ Nat.gcd (Nat.gcd r s) n := dvd_refl _
  rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff] at gh
  have gp : 0 < g := Nat.pos_of_dvd_of_pos gh.1.1 hr
  have aux (x : ℕ) (hx : g ∣ x) (he : x / g % 2 = 0) : g * 2 ∣ x := by
    obtain ⟨y,hy⟩ := Nat.dvd_of_mod_eq_zero he
    exact ⟨y, by rw [mul_assoc, ← hy, Nat.mul_div_cancel' hx]⟩
  have hd : g * 2 ∣ g := Nat.dvd_gcd
    (Nat.dvd_gcd (aux _ gh.1.1 h.1) (aux _ gh.1.2 h.2.1)) (aux _ gh.2 h.2.2)
  have := Nat.le_of_dvd gp hd
  omega

variable {l : Fin 3 → ℕ}

def tv (l : Fin 3 → ℕ) (i : Fin 3) (n : ℕ) : ThetaVertex l :=
  if n = 0 then .inl 0 else if h : n - 1 < l i - 1 then
    .inr ⟨i, ⟨n-1,h⟩⟩ else .inl 1

@[simp] theorem tv0 (i : Fin 3) : tv l i 0 = .inl 0 := by simp [tv]

theorem tvL (i : Fin 3) (h : 2 ≤ l i) : tv l i (l i) = .inl 1 := by
  simp [tv, show l i ≠ 0 by omega]

theorem tvI (i : Fin 3) (j : Fin (l i - 1)) :
    tv l i (j.val + 1) = .inr ⟨i,j⟩ := by simp [tv, j.isLt]

theorem tv_edge (hl : ∀ i, 2 ≤ l i) (i : Fin 3) (n : ℕ) (h : n < l i) :
    (thetaGraph l).Adj (tv l i n) (tv l i (n+1)) := by
  have := hl i
  by_cases hn : n = 0
  · subst n
    simp [tv, show 0 < l i - 1 by omega, thetaGraph]
  by_cases hn' : n + 1 = l i
  · rw [hn', tvL i this]
    simp [tv, hn, show n-1 < l i - 1 by omega, thetaGraph]
    omega
  have ne : n - 1 ≠ n := by omega
  simp only [tv, ite_eq_right hn, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
    dite_eq_left (show n-1 < l i - 1 by omega), dite_eq_left (show n < l i - 1 by omega)]
  refine ⟨fun he => ne ?_, Or.inl ⟨rfl, by dsimp; omega⟩⟩
  exact congrArg (fun x : Σ j, Fin (l j - 1) => x.2.val) (Sum.inr.inj he)

theorem tv_edges (hl : ∀ i, 2 ≤ l i) {x y : ThetaVertex l} (h : (thetaGraph l).Adj x y) :
    ∃ i n, n < l i ∧ ((x = tv l i n ∧ y = tv l i (n+1)) ∨
      (y = tv l i n ∧ x = tv l i (n+1))) := by
  have term (u : Fin 2) (i : Fin 3) (j : Fin (l i - 1))
      (ht : (thetaGraph l).Adj (.inl u) (.inr ⟨i,j⟩)) :
      ∃ n, n < l i ∧ ((Sum.inl u = tv l i n ∧ Sum.inr ⟨i,j⟩ = tv l i (n+1)) ∨
        (Sum.inr ⟨i,j⟩ = tv l i n ∧ Sum.inl u = tv l i (n+1))) := by
    have := hl i
    rcases ht.2 with ⟨rfl,hj⟩ | ⟨rfl,hj⟩
    · exact ⟨j.val, by omega, .inl ⟨by rw [hj,tv0], (tvI i j).symm⟩⟩
    · exact ⟨j.val+1, by omega, .inr ⟨(tvI i j).symm,
        by rw [show j.val+1+1 = l i by omega, tvL i this]⟩⟩
  rcases x with u | ⟨i,j⟩ <;> rcases y with v | ⟨k,m⟩
  · have h1 : ¬ ∃ i, l i = 1 := fun ⟨i,hi⟩ => by have := hl i; omega
    simp [thetaGraph,h1] at h
  · exact ⟨k,term u k m h⟩
  · obtain ⟨n,hn,h'⟩ := term v i j h.symm
    exact ⟨i,n,hn,h'.symm⟩
  · rcases h.2 with ⟨rfl,hj⟩ | ⟨rfl,hj⟩
    · exact ⟨i,j.val+1,by omega,.inl ⟨(tvI _ _).symm,by rw [hj,tvI]⟩⟩
    · exact ⟨k,m.val+1,by omega,.inr ⟨(tvI _ _).symm,by rw [hj,tvI]⟩⟩

theorem tv_all (hl : ∀ i, 2 ≤ l i) (v : ThetaVertex l) :
    ∃ i n, n ≤ l i ∧ v = tv l i n := by
  rcases v with u | ⟨i,j⟩
  · fin_cases u
    · exact ⟨0,0,Nat.zero_le _,rfl⟩
    · exact ⟨0,l 0,le_rfl,(tvL _ (hl 0)).symm⟩
  · exact ⟨i,j.val+1,by omega,(tvI _ _).symm⟩

open SimpleGraph

theorem tv_lipschitz (hl : ∀ i, 2 ≤ l i) (f : ThetaVertex l → ℕ)
    (step : ∀ i n, n < l i → f (tv l i n) ≤ f (tv l i (n+1)) + 1 ∧
      f (tv l i (n+1)) ≤ f (tv l i n) + 1)
    {x y} (p : (thetaGraph l).Walk x y) : f x ≤ f y + p.length := by
  induction p with
  | nil => simp
  | @cons u v w e p ih =>
    have h : f u ≤ f v + 1 := by
      obtain ⟨i,n,hn,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := tv_edges hl e
      · exact (step i n hn).1
      · exact (step i n hn).2
    rw [Walk.length_cons]
    omega

theorem tv_walk (hl : ∀ i, 2 ≤ l i) (i : Fin 3) (m n : ℕ) (hm : m ≤ n) (hn : n ≤ l i) :
    ∃ p : (thetaGraph l).Walk (tv l i m) (tv l i n), p.length = n - m := by
  induction n, hm using Nat.le_induction with
  | base => exact ⟨.nil,by simp⟩
  | succ n h ih =>
    obtain ⟨p,hp⟩ := ih (by omega)
    exact ⟨p.concat (tv_edge hl i n hn), by rw [Walk.length_concat, hp]; omega⟩

theorem tv_bound (hl : ∀ i, 2 ≤ l i) (w : ThetaVertex l) (i : Fin 3)
    (m n : ℕ) (hm : m ≤ l i) (hn : n ≤ l i) :
    (thetaGraph l).dist (tv l i m) w ≤ (thetaGraph l).dist (tv l i n) w +
      (m - n + (n - m)) := by
  rcases le_total m n with h | h
  · obtain ⟨p,hp⟩ := tv_walk hl i m n h hn
    have ha := Reachable.dist_triangle_left (show (thetaGraph l).Reachable _ _ from ⟨p⟩) w
    have hb := dist_le p
    omega
  · obtain ⟨p,hp⟩ := tv_walk hl i n m h hm
    have ha := Reachable.dist_triangle_left (show (thetaGraph l).Reachable _ _ from ⟨p.reverse⟩) w
    have hb := dist_le p.reverse
    rw [Walk.length_reverse] at hb
    omega

def td (l : Fin 3 → ℕ) (u v : ℕ) (f : Fin 3 → ℕ → ℕ) : ThetaVertex l → ℕ
  | .inl i => if i = 0 then u else v
  | .inr ⟨i,j⟩ => f i (j.val+1)

theorem td_eq (hl : ∀ i, 2 ≤ l i) (u v : ℕ) (f : Fin 3 → ℕ → ℕ)
    (hf : ∀ i, f i 0 = u ∧ f i (l i) = v)
    (i : Fin 3) (n : ℕ) (hn : n ≤ l i) : td l u v f (tv l i n) = f i n := by
  by_cases h : n = 0
  · subst n; simpa [td] using (hf i).1.symm
  by_cases h' : n = l i
  · subst n; rw [tvL i (hl i), (hf i).2]; rfl
  simp [td, tv, h, show n-1 < l i - 1 by omega, show n-1+1=n by omega]

theorem td_lower (hl : ∀ i, 2 ≤ l i) (u v : ℕ) (f : Fin 3 → ℕ → ℕ)
    (hf : ∀ i, f i 0 = u ∧ f i (l i) = v)
    (hs : ∀ i n, n < l i → f i n ≤ f i (n+1) + 1 ∧ f i (n+1) ≤ f i n + 1)
    (k : Fin 3) (x : ℕ) (hx : x ≤ l k) (hz : f k x = 0)
    (i : Fin 3) (n : ℕ) (hn : n ≤ l i) :
    f i n ≤ (thetaGraph l).dist (tv l i n) (tv l k x) := by
  obtain ⟨p,_⟩ := tv_walk hl i 0 n (by omega) hn
  obtain ⟨q,_⟩ := tv_walk hl k 0 x (by omega) hx
  rw [tv0] at p q
  obtain ⟨w,hw⟩ := Reachable.exists_walk_length_eq_dist
    (show (thetaGraph l).Reachable (tv l i n) (tv l k x) from ⟨p.reverse.append q⟩)
  have h := tv_lipschitz hl (td l u v f) (by
    intro j m hm
    rw [td_eq hl u v f hf j m hm.le, td_eq hl u v f hf j (m+1) hm]
    exact hs j m hm) w
  rwa [td_eq hl u v f hf i n hn, td_eq hl u v f hf k x hx, hz, zero_add, hw] at h

theorem td_upper (hl : ∀ i, 2 ≤ l i) (k : Fin 3) (x : ℕ) (hx : x ≤ l k)
    (v : ℕ) (hv : (thetaGraph l).dist (.inl 1) (tv l k x) ≤ v)
    (i : Fin 3) (n : ℕ) (hn : n ≤ l i) :
    (thetaGraph l).dist (tv l i n) (tv l k x) ≤ min (x+n) (v+(l i-n)) := by
  have h := tv_bound hl (tv l k x) k 0 x (by omega) hx
  rw [tv0, SimpleGraph.dist_self] at h
  have h1 := tv_bound hl (tv l k x) i n 0 hn (by omega)
  have h2 := tv_bound hl (tv l k x) i n (l i) hn le_rfl
  rw [tv0] at h1
  rw [tvL i (hl i)] at h2
  omega

variable {a b c : ℕ}

theorem th_len (ha : 2 ≤ a) (hb : a < b) (hc : b < c) :
    ∀ i, 2 ≤ thetaLengths a b c i := by
  intro i; fin_cases i <;> simp [thetaLengths] <;> omega

def tb (l : Fin 3 → ℕ) (x : ℕ) (i : Fin 3) (n : ℕ) :=
  if i = 1 then n-x+(x-n) else min (x+n) (l 1-x+(l i-n))

def tc (l : Fin 3 → ℕ) (i : Fin 3) (n : ℕ) :=
  if i = 2 then min (n-1+(1-n)) (l 0+1+(l i-n)) else min (1+n) (l 0+1+(l i-n))

theorem tb_eq (ha : 2 ≤ a) (hb : a < b) (hc : b < c) (x : ℕ)
    (hx : x = (b-a+1)/2) (i : Fin 3) (n : ℕ) (hn : n ≤ thetaLengths a b c i) :
    let L := thetaLengths a b c
    (thetaGraph L).dist (tv L i n) (tv L 1 x) = tb L x i n := by
  intro L
  have hl : ∀ i, 2 ≤ L i := th_len ha hb hc
  have h1 : L 1 = b := rfl
  have hm : x ≤ L 1 := by omega
  apply le_antisymm
  · by_cases hi : i = 1
    · subst i
      simpa [tb] using tv_bound hl (tv L 1 x) 1 n x hn hm
    · simp only [tb,ite_eq_right hi]
      apply td_upper hl 1 x hm (L 1-x) _ i n hn
      have h := tv_bound hl (tv L 1 x) 1 (L 1) x le_rfl hm
      rw [tvL 1 (hl 1),SimpleGraph.dist_self] at h
      omega
  · apply td_lower hl x (b-x) (tb L x) _ _ 1 x hm _ i n hn
    · intro j; fin_cases j <;> simp [tb,L,thetaLengths] <;> omega
    · intro j m h
      change m < L j at h
      unfold tb; split <;> omega
    · simp [tb]

theorem tc_eq (ha : 2 ≤ a) (hb : a < b) (hc : b < c)
    (i : Fin 3) (n : ℕ) (hn : n ≤ thetaLengths a b c i) :
    let L := thetaLengths a b c
    (thetaGraph L).dist (tv L i n) (tv L 2 1) = tc L i n := by
  intro L
  have hl : ∀ i, 2 ≤ L i := th_len ha hb hc
  have hm : 1 ≤ L 2 := le_trans (by decide : 1 ≤ 2) (hl 2)
  apply le_antisymm
  · have hv : (thetaGraph L).dist (.inl 1) (tv L 2 1) ≤ L 0 + 1 := by
      have h := tv_bound hl (tv L 2 1) 0 (L 0) 0 le_rfl (by omega)
      rw [tvL 0 (hl 0),tv0] at h
      have h' := tv_bound hl (tv L 2 1) 2 0 1 (by omega) hm
      rw [tv0, SimpleGraph.dist_self] at h'
      omega
    have h := td_upper hl 2 1 hm _ hv i n hn
    unfold tc
    split
    · subst i
      have h' := tv_bound hl (tv L 2 1) 2 n 1 hn hm
      rw [SimpleGraph.dist_self] at h'
      exact le_min (by simpa using h') (le_trans h (min_le_right _ _))
    · exact h
  · apply td_lower hl 1 (a+1) (tc L) _ _ 2 1 hm _ i n hn
    · intro j; fin_cases j <;> simp [tc,L,thetaLengths] <;> omega
    · intro j m h
      change m < L j at h
      unfold tc; split <;> omega
    · simp [tc]

theorem th_sep0 (ha : 2 ≤ a) (hb : a < b) (hc : b < c) (x : ℕ) (hx : x = (b-a+1)/2)
    (j : Fin 3) (m n : ℕ) (hm : m ≤ thetaLengths a b c 0) (hn : n ≤ thetaLengths a b c j)
    (h : tb (thetaLengths a b c) x 0 m = tb (thetaLengths a b c) x j n)
    (h' : tc (thetaLengths a b c) 0 m = tc (thetaLengths a b c) j n) :
    tv (thetaLengths a b c) 0 m = tv (thetaLengths a b c) j n := by
  have hl := th_len ha hb hc
  by_cases h0 : m = 0 ∧ n = 0
  · rw [h0.1,h0.2,tv0,tv0]
  by_cases hL : m = thetaLengths a b c 0 ∧ n = thetaLengths a b c j
  · rw [hL.1,hL.2,tvL 0 (hl 0),tvL j (hl j)]
  suffices 0 = j ∧ m = n by rw [this.1,this.2]
  fin_cases j <;> simp [tb,tc,thetaLengths] at hm hn hL h h' ⊢ <;> omega

theorem th_sep1 (ha : 2 ≤ a) (hb : a < b) (hc : b < c) (x : ℕ) (hx : x = (b-a+1)/2)
    (j : Fin 3) (m n : ℕ) (hm : m ≤ thetaLengths a b c 1) (hn : n ≤ thetaLengths a b c j)
    (h : tb (thetaLengths a b c) x 1 m = tb (thetaLengths a b c) x j n)
    (h' : tc (thetaLengths a b c) 1 m = tc (thetaLengths a b c) j n) :
    tv (thetaLengths a b c) 1 m = tv (thetaLengths a b c) j n := by
  have hl := th_len ha hb hc
  by_cases h0 : m = 0 ∧ n = 0
  · rw [h0.1,h0.2,tv0,tv0]
  by_cases hL : m = thetaLengths a b c 1 ∧ n = thetaLengths a b c j
  · rw [hL.1,hL.2,tvL 1 (hl 1),tvL j (hl j)]
  suffices 1 = j ∧ m = n by rw [this.1,this.2]
  fin_cases j <;> simp [tb,tc,thetaLengths] at hm hn hL h h' ⊢ <;> omega

theorem th_sep2 (ha : 2 ≤ a) (hb : a < b) (hc : b < c) (x : ℕ) (hx : x = (b-a+1)/2)
    (j : Fin 3) (m n : ℕ) (hm : m ≤ thetaLengths a b c 2) (hn : n ≤ thetaLengths a b c j)
    (h : tb (thetaLengths a b c) x 2 m = tb (thetaLengths a b c) x j n)
    (h' : tc (thetaLengths a b c) 2 m = tc (thetaLengths a b c) j n) :
    tv (thetaLengths a b c) 2 m = tv (thetaLengths a b c) j n := by
  have hl := th_len ha hb hc
  by_cases h0 : m = 0 ∧ n = 0
  · rw [h0.1,h0.2,tv0,tv0]
  by_cases hL : m = thetaLengths a b c 2 ∧ n = thetaLengths a b c j
  · rw [hL.1,hL.2,tvL 2 (hl 2),tvL j (hl j)]
  suffices 2 = j ∧ m = n by rw [this.1,this.2]
  fin_cases j <;> simp [tb,tc,thetaLengths] at hm hn hL h h' ⊢ <;> omega

theorem th_sep (ha : 2 ≤ a) (hb : a < b) (hc : b < c) (x : ℕ) (hx : x = (b-a+1)/2)
    (i j : Fin 3) (m n : ℕ) (hm : m ≤ thetaLengths a b c i) (hn : n ≤ thetaLengths a b c j)
    (h : tb (thetaLengths a b c) x i m = tb (thetaLengths a b c) x j n)
    (h' : tc (thetaLengths a b c) i m = tc (thetaLengths a b c) j n) :
    tv (thetaLengths a b c) i m = tv (thetaLengths a b c) j n := by
  fin_cases i
  · exact th_sep0 ha hb hc x hx j m n hm hn h h'
  · exact th_sep1 ha hb hc x hx j m n hm hn h h'
  · exact th_sep2 ha hb hc x hx j m n hm hn h h'

theorem th_obstruct (hl : ∀ i, 2 ≤ l i) (w : ThetaVertex l)
    (hinj : Function.Injective (fun v => (thetaGraph l).dist w v)) : False := by
  let u : ThetaVertex l := .inl 0
  let p (i : Fin 3) : ThetaVertex l := .inr ⟨i,⟨0,by have := hl i; omega⟩⟩
  have hp (i : Fin 3) : (thetaGraph l).Adj u (p i) := by
    exact ⟨by simp [u,p], Or.inl ⟨rfl,rfl⟩⟩
  have ne (i : Fin 3) : (thetaGraph l).dist w u ≠ (thetaGraph l).dist w (p i) :=
    fun h => (hp i).ne (hinj h)
  have nd (i j : Fin 3) (h : i ≠ j) : (thetaGraph l).dist w (p i) ≠ (thetaGraph l).dist w (p j) :=
    fun e => h (congrArg Sigma.fst (Sum.inr.inj (hinj e)))
  have d (i : Fin 3) := (hp i).diff_dist_adj (u := w)
  have d0 := d 0
  have d1 := d 1
  have d2 := d 2
  have h0 := ne 0
  have h1 := ne 1
  have h2 := ne 2
  have h01 := nd 0 1 (by decide)
  have h02 := nd 0 2 (by decide)
  have h12 := nd 1 2 (by decide)
  omega

theorem th_metric (ha : 2 ≤ a) (hb : a < b) (hc : b < c) :
    metricDimension (thetaGraph (thetaLengths a b c)) = 2 := by
  classical
  let L := thetaLengths a b c
  have hl : ∀ i, 2 ≤ L i := th_len ha hb hc
  let x := (b-a+1)/2
  let S : Finset (ThetaVertex L) := {tv L 1 x, tv L 2 1}
  let G := thetaGraph L
  let R := {n : ℕ | ∃ T : Finset (ThetaVertex L), T.card = n ∧
    ∀ u v, u ≠ v → ∃ w ∈ T, G.dist u w ≠ G.dist v w}
  have hS : S.card ∈ R := by
    refine ⟨S,rfl,?_⟩
    intro u v huv
    obtain ⟨i,m,hm,rfl⟩ := tv_all hl u
    obtain ⟨j,n,hn,rfl⟩ := tv_all hl v
    by_contra! h
    apply huv
    apply th_sep ha hb hc x rfl i j m n hm hn
    · rw [← tb_eq ha hb hc x rfl i m hm, ← tb_eq ha hb hc x rfl j n hn]
      exact h _ (by simp [S,L])
    · rw [← tc_eq ha hb hc i m hm, ← tc_eq ha hb hc j n hn]
      exact h _ (by simp [S,L])
  change sInf R = 2
  apply le_antisymm
  · exact (Nat.sInf_le hS).trans ((Finset.card_insert_le _ _).trans (by simp))
  · obtain ⟨T,ht,hr⟩ := Nat.sInf_mem (show R.Nonempty from ⟨_,hS⟩)
    by_contra! h
    have he := Finset.card_le_one.mp (show T.card ≤ 1 by omega)
    obtain ⟨w,hw,_⟩ := hr (.inl 0) (.inl 1) (by simp)
    apply th_obstruct hl w
    intro u v huv
    by_contra hne
    obtain ⟨z,hz,hz'⟩ := hr u v hne
    rw [he z hz w hw, SimpleGraph.dist_comm, SimpleGraph.dist_comm (v := w) (u := v)] at hz'
    exact hz' huv

noncomputable def th_val (e : ℝ) (g k : ℕ) :=
  2 - 2 * e * cos ((k : ℝ) * π / (g : ℝ))

variable {e : ℝ} {g k : ℕ}

theorem th_ang (hk : 1 ≤ k) (hg : k < g) :
    0 < (k : ℝ)*π/g ∧ (k : ℝ)*π/g < π := by
  have hp : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have h : (k : ℝ) < g := by exact_mod_cast hg
  have : 0 < (k : ℝ) := by exact_mod_cast hk
  exact ⟨by positivity,(div_lt_iff₀ hp).mpr (by rw [mul_comm π]; gcongr)⟩

theorem th_inj (he : e = 1 ∨ e = -1) {s : Set ℕ}
    (hs : ∀ k ∈ s, 1 ≤ k ∧ k < g) : Set.InjOn (th_val e g) s := by
  intro i hi j hj eq
  obtain ⟨a1,a2⟩ := hs i hi
  obtain ⟨b1,b2⟩ := hs j hj
  have ha := th_ang a1 a2
  have hb := th_ang b1 b2
  have hn : 2*e ≠ 0 := by rcases he with rfl|rfl <;> norm_num
  have h := Real.injOn_cos ⟨ha.1.le,ha.2.le⟩ ⟨hb.1.le,hb.2.le⟩
    (mul_left_cancel₀ hn (sub_right_injective (b := (2 : ℝ)) eq))
  have hg : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero ((div_left_inj' hg).mp h)

def th_block (g t : ℕ) : Set ℕ :=
  (fun j => 2*j+t) '' (Finset.range ((g+1-t)/2) : Set ℕ)

theorem th_block_iff (gp : 0 < g) {t : ℕ} (ht : t ≤ 1) :
    k ∈ th_block g (2-t) ↔ 1 ≤ k ∧ k < g ∧ k % 2 = t := by
  simp only [th_block, Set.mem_image, Finset.mem_coe, Finset.mem_range]
  constructor
  · rintro ⟨j,hj,rfl⟩; omega
  · intro h
    exact ⟨(k-(2-t))/2,by omega,by omega⟩

theorem th_block_card (g t : ℕ) : (th_block g t).encard = ↑((g+1-t)/2) := by
  have h : Function.Injective (fun j : ℕ => 2*j+t) := by intro i j; dsimp; omega
  rw [th_block,h.encard_image,Set.encard_coe_eq_coe_finsetCard,Finset.card_range]

theorem th_common_card (gp : 0 < g) (he : e = 1 ∨ e = -1) :
    (commonDoubles g e).encard = ↑((g-1)/2) := by
  have h (k : ℕ) : k ∈ th_block g 2 ↔ 1 ≤ k ∧ k < g ∧ k % 2 = 0 :=
    th_block_iff gp (by decide : 0 ≤ 1)
  have eq : commonDoubles g e = th_val e g '' th_block g 2 := by
    ext x
    constructor
    · rintro ⟨j,hj,hg,rfl⟩
      exact ⟨2*j,(h _).mpr (by omega),by unfold th_val; push_cast; ring_nf⟩
    · rintro ⟨k,hk,rfl⟩
      rw [h] at hk
      refine ⟨k/2,by omega,by omega,?_⟩
      have h' : (k : ℝ) = 2*((k/2 : ℕ) : ℝ) := by exact_mod_cast (show k = 2*(k/2) by omega)
      unfold th_val
      rw [h']; ring_nf
  rw [eq,(th_inj he (fun k hk => ⟨((h k).mp hk).1,((h k).mp hk).2.1⟩)).encard_image,
    th_block_card, show g+1-2 = g-1 by omega]

def th_ks (g u v w : ℕ) (e : ℝ) := {k : ℕ | 1 ≤ k ∧ k < g ∧
  k*u%2 = k*v%2 ∧ e = (if k*w%2 = k*u%2 then (1:ℝ) else -1)}

theorem th_ks_eq (gp : 0 < g) (u v w : ℕ) (e : ℝ) :
    th_ks g u v w e = (if e = 1 then th_block g 2 else ∅) ∪
      (if u%2 = v%2 ∧ e = (if w%2 = u%2 then 1 else -1) then th_block g 1 else ∅) := by
  classical
  ext k
  have h0 : k ∈ th_block g 2 ↔ 1 ≤ k ∧ k < g ∧ k%2 = 0 :=
    th_block_iff gp (by decide : 0 ≤ 1)
  have h1 : k ∈ th_block g 1 ↔ 1 ≤ k ∧ k < g ∧ k%2 = 1 :=
    th_block_iff gp (by decide : 1 ≤ 1)
  have hm (n : ℕ) : k*n%2 = (k%2*n)%2 := by rw [Nat.mod_mul_mod]
  rcases (show k%2 = 0 ∨ k%2 = 1 by omega) with h | h <;>
    simp only [th_ks, Set.mem_ofPred_eq, Set.mem_union, hm u, hm v, hm w, h] <;>
    split_ifs <;> simp_all

theorem th_pair_card {r s m : ℕ} (hr : 0 < r) (he : e = 1 ∨ e = -1) :
    (pairDoubles r s m e).encard = ↑(pairCount r s m e) := by
  classical
  let g := Nat.gcd (Nat.gcd r s) (m-1)
  let u := r/g
  let v := s/g
  let w := (m-1)/g
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hr)
  have h : ¬ (u%2=0 ∧ v%2=0 ∧ w%2=0) := th_not_all_even hr
  have eq : pairDoubles r s m e = th_val e g '' th_ks g u v w e := by
    ext x
    constructor
    · rintro ⟨k,h1,h2,h3,h4,rfl⟩
      exact ⟨k,⟨h1,h2,h3,h4⟩,rfl⟩
    · rintro ⟨k,⟨h1,h2,h3,h4⟩,rfl⟩
      exact ⟨k,h1,h2,h3,h4,rfl⟩
  have hi : Set.InjOn (th_val e g) (th_ks g u v w e) :=
    th_inj he fun _ hk => ⟨hk.1,hk.2.1⟩
  have hd : Disjoint (th_block g 2) (th_block g 1) := by
    apply Set.disjoint_left.mpr
    intro k hk hk'
    have := (th_block_iff gp (by decide : 0 ≤ 1)).mp (show k ∈ th_block g (2-0) from hk)
    have := (th_block_iff gp (by decide : 1 ≤ 1)).mp (show k ∈ th_block g (2-1) from hk')
    omega
  rw [eq,hi.encard_image, th_ks_eq gp]
  change _ = (↑(if e = 1 then (g-1)/2 + (if u%2=1 ∧ v%2=1 ∧ w%2=1 then g/2 else 0)
    else if u%2=v%2 ∧ u%2 ≠ w%2 then g/2 else 0) : ENat)
  have h1 : g+1-2 = g-1 := by omega
  rcases he with rfl|rfl <;> norm_num <;>
    split_ifs <;> first | exfalso; omega | simp [Set.encard_union_eq hd, th_block_card,h1]

noncomputable def tp (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n+2 => t*tp t (n+1)-tp t n

@[simp] theorem tp_zero (t : ℝ) : tp t 0 = 0 := rfl
@[simp] theorem tp_one (t : ℝ) : tp t 1 = 1 := rfl
theorem tp_rec (t : ℝ) (n : ℕ) : tp t (n+2) = t*tp t (n+1)-tp t n := by rw [tp]

theorem tp_inv (t : ℝ) (n : ℕ) :
    tp t (n+1)^2 + tp t n ^2 - t*tp t (n+1)*tp t n = 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [tp_rec]
    linear_combination ih

theorem tp_trig (y : ℝ) (n : ℕ) :
    tp (2*cos y) n * sin y = sin (n*y) ∧
    tp (2*cos y) (n+1) = cos (n*y) + tp (2*cos y) n * cos y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tp_rec, Nat.cast_add, Nat.cast_one, add_mul, one_mul, sin_add, cos_add]
    constructor
    · rw [ih.2,← ih.1]; ring
    · rw [ih.2,← ih.1]
      linear_combination tp (2*cos y) n * Real.sin_sq_add_cos_sq y

def tsign (t : ℝ) (n : ℕ) (s : ℝ) := tp t n = 0 ∧ tp t (n+1) = s

theorem th_mult_angle {n : ℕ} (hd : g ∣ n) (hg : 0 < g) (k : ℕ) :
    (n : ℝ) * ((k : ℝ)*π/g) = ((k*(n/g) : ℕ) : ℝ) * π := by
  have h : (g : ℝ)*((n/g : ℕ) : ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' hd
  have hn : (g : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  linear_combination -k * h

theorem th_pow (n : ℕ) : (-1:ℝ)^n = if n%2 = 0 then 1 else -1 := by
  rw [show n = n % 2 + 2*(n/2) from (Nat.mod_add_div _ _).symm,pow_add,pow_mul]
  rcases (show n%2 = 0 ∨ n%2 = 1 by omega) with h|h <;>
    norm_num [h,Nat.add_mod,Nat.mul_mod]

theorem th_sign {n : ℕ} (hk : 1 ≤ k) (hg : k < g) (hd : g ∣ n) :
    tsign (2*cos (k*π/g)) n ((-1)^(k*(n/g))) := by
  have h := tp_trig (k*π/g) n
  rw [th_mult_angle hd (by omega) k, Real.sin_nat_mul_pi,Real.cos_nat_mul_pi] at h
  have hs := (Real.sin_pos_of_pos_of_lt_pi (th_ang hk hg).1 (th_ang hk hg).2).ne'
  have h0 := (mul_eq_zero.mp h.1).resolve_right hs
  exact ⟨h0,by rw [h.2,h0,zero_mul,add_zero]⟩

theorem th_gcd_sin {y : ℝ} (h : sin (a*y) = 0) (h' : sin (b*y) = 0) :
    sin ((Nat.gcd a b : ℕ)*y) = 0 := by
  obtain ⟨u,hu⟩ := Real.sin_eq_zero_iff.mp h
  obtain ⟨v,hv⟩ := Real.sin_eq_zero_iff.mp h'
  apply Real.sin_eq_zero_iff.mpr
  refine ⟨u*Nat.gcdA a b + v*Nat.gcdB a b,?_⟩
  have he : (Nat.gcd a b : ℝ) = (a:ℝ)*Nat.gcdA a b + (b:ℝ)*Nat.gcdB a b := by
    exact_mod_cast Nat.gcd_eq_gcd_ab a b
  push_cast
  rw [he]
  linear_combination (Nat.gcdA a b : ℝ) * hu + (Nat.gcdB a b : ℝ) * hv

theorem th_gcd_angle {y : ℝ} (hy : 0 < y) (hy' : y < π) (ha : 0 < a)
    (h : tp (2*cos y) a = 0) (h' : tp (2*cos y) b = 0) (h'' : tp (2*cos y) c = 0) :
    let d := Nat.gcd (Nat.gcd a b) c
    ∃ k : ℕ, 1 ≤ k ∧ k < d ∧ y = k*π/d := by
  intro d
  have H (n : ℕ) (hn : tp (2*cos y) n = 0) : sin (n*y) = 0 := by
    rw [← (tp_trig y n).1,hn,zero_mul]
  have hd : sin (d*y) = 0 := th_gcd_sin (th_gcd_sin (H _ h) (H _ h')) (H _ h'')
  have hp : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ ha)
  obtain ⟨z,hz⟩ := Real.sin_eq_zero_iff.mp hd
  have hz' : (0:ℝ) < z := pos_of_mul_pos_left (hz.symm ▸ (show 0 < (d:ℝ)*y by positivity)) Real.pi_pos.le
  have hz'' : (z:ℝ) < d := lt_of_mul_lt_mul_right (by rw [hz]; gcongr) Real.pi_pos.le
  have h1 : 0 < z := by exact_mod_cast hz'
  have h2 : z < d := by exact_mod_cast hz''
  exact ⟨z.toNat,by omega,by omega,by
    rw [eq_div_iff (by positivity : (d:ℝ) ≠ 0),mul_comm,← hz]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg h1.le).symm⟩

def th_two (t e : ℝ) (a b c : ℕ) :=
  ∃ s : ℝ, tsign t a s ∧ tsign t b s ∧ tsign t (c-1) (e*s)

def th_three (t : ℝ) (a b c : ℕ) :=
  ∃ s : ℝ, tsign t a s ∧ tsign t b s ∧ tsign t c s

theorem th_esq (he : e = 1 ∨ e = -1) : e*e = 1 := by
  rcases he with rfl|rfl <;> norm_num

theorem th_pair_parity (u v w : ℕ) (he : e = 1 ∨ e = -1) :
    ((-1:ℝ)^v = (-1)^u ∧ (-1:ℝ)^w = e*(-1)^u) ↔
    (u%2 = v%2 ∧ e = if w%2 = u%2 then 1 else -1) := by
  rw [th_pow,th_pow,th_pow]
  rcases he with rfl|rfl <;> split_ifs <;> norm_num <;> omega

theorem th_gcd_dvd (a b c : ℕ) :
    let d := Nat.gcd (Nat.gcd a b) c
    d ∣ a ∧ d ∣ b ∧ d ∣ c := by
  intro d
  have h : d ∣ Nat.gcd (Nat.gcd a b) c := dvd_refl _
  rw [Nat.dvd_gcd_iff,Nat.dvd_gcd_iff] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem th_pair_entry (_ha : 0 < a) (he : e = 1 ∨ e = -1) (k : ℕ)
    (hk : 1 ≤ k) (hg : k < Nat.gcd (Nat.gcd a b) (c-1)) :
    let g := Nat.gcd (Nat.gcd a b) (c-1)
    th_two (2*cos (k*π/g)) e a b c ↔
      k*(a/g)%2 = k*(b/g)%2 ∧ e = (if k*((c-1)/g)%2 = k*(a/g)%2 then 1 else -1) := by
  intro g
  obtain ⟨da,db,dc⟩ := th_gcd_dvd a b (c-1)
  obtain ⟨a1,a2⟩ := th_sign hk hg da
  obtain ⟨b1,b2⟩ := th_sign hk hg db
  obtain ⟨c1,c2⟩ := th_sign hk hg dc
  rw [← th_pair_parity _ _ _ he]
  constructor
  · rintro ⟨s,⟨_,sa⟩,⟨_,sb⟩,⟨_,sc⟩⟩
    exact ⟨b2.symm.trans (sb.trans (sa.symm.trans a2)),
      c2.symm.trans (sc.trans (congrArg (e * ·) (sa.symm.trans a2)))⟩
  · rintro ⟨h,h'⟩
    exact ⟨_,⟨a1,a2⟩,⟨b1,b2.trans h⟩,⟨c1,c2.trans h'⟩⟩

theorem th_pair_in {x : ℝ} (ha : 0 < a) (he : e = 1 ∨ e = -1)
    (h : x ∈ pairDoubles a b c e) : th_two (e*(2-x)) e a b c := by
  obtain ⟨k,hk,hg,h1,h2,rfl⟩ := h
  have H := (th_pair_entry (b:=b) (c:=c) ha he k hk hg).mpr ⟨h1,h2⟩
  convert H using 1
  linear_combination 2*cos (k*π/((Nat.gcd (Nat.gcd a b) (c-1)):ℝ)) * th_esq he

theorem th_pair_out {x y : ℝ} (ha : 0 < a) (he : e = 1 ∨ e = -1)
    (hy : 0 < y) (hy' : y < π) (ht : e*(2-x) = 2*cos y)
    (h : th_two (e*(2-x)) e a b c) : x ∈ pairDoubles a b c e := by
  rw [ht] at h
  obtain ⟨k,hk,hg,rfl⟩ := th_gcd_angle hy hy' ha h.choose_spec.1.1
    h.choose_spec.2.1.1 h.choose_spec.2.2.1
  obtain ⟨h1,h2⟩ := (th_pair_entry (b:=b) (c:=c) ha he k hk hg).mp h
  refine ⟨k,hk,hg,h1,h2,?_⟩
  linear_combination -e * ht + (2-x) * th_esq he

theorem th_shift_ne {t s : ℝ} (hc : 1 ≤ c) (h : tsign t (c-1) s) : tp t c ≠ 0 := by
  have hi := tp_inv t (c-1)
  rw [h.1,Nat.sub_add_cancel hc] at hi
  intro hz
  norm_num [hz] at hi

theorem th_pair_pattern {x : ℝ} (ha : 0 < a) (hc : 1 ≤ c) (he : e = 1 ∨ e = -1)
    (h : x ∈ pairDoubles a b c e) :
    tp (e*(2-x)) a = 0 ∧ tp (e*(2-x)) b = 0 ∧ tp (e*(2-x)) c ≠ 0 := by
  obtain ⟨_,ha',hb',hc'⟩ := th_pair_in ha he h
  exact ⟨ha'.1,hb'.1,th_shift_ne hc hc'⟩

theorem th_common_in {x : ℝ} (he : e = 1 ∨ e = -1)
    (h : x ∈ commonDoubles (Nat.gcd (Nat.gcd a b) c) e) :
    th_three (e*(2-x)) a b c := by
  let d := Nat.gcd (Nat.gcd a b) c
  obtain ⟨j,hj,hg,rfl⟩ := h
  have hk : 1 ≤ 2*j := by omega
  have hd : 2*j < d := by omega
  have eq : e*(2-(2-2*e*cos (2*π*j/d))) = 2*cos (((2*j:ℕ):ℝ)*π/d) := by
    push_cast
    rw [show (2:ℝ)*π*j = 2*j*π by ring]
    linear_combination 2*cos (2*j*π/d) * th_esq he
  rw [eq]
  obtain ⟨da,db,dc⟩ := th_gcd_dvd a b c
  have aux (n : ℕ) (hn : d ∣ n) : tsign (2*cos (((2*j:ℕ):ℝ)*π/d)) n 1 := by
    simpa [mul_assoc,pow_mul] using th_sign hk hd hn
  exact ⟨1,aux _ da,aux _ db,aux _ dc⟩

theorem th_common_out {x y : ℝ} (ha : 0 < a) (he : e = 1 ∨ e = -1)
    (mix : a%2 ≠ b%2 ∨ a%2 ≠ c%2)
    (hy : 0 < y) (hy' : y < π) (ht : e*(2-x) = 2*cos y)
    (h : th_three (e*(2-x)) a b c) : x ∈ commonDoubles (Nat.gcd (Nat.gcd a b) c) e := by
  rw [ht] at h
  obtain ⟨s,⟨a0,sa⟩,⟨b0,sb⟩,⟨c0,sc⟩⟩ := h
  let d := Nat.gcd (Nat.gcd a b) c
  obtain ⟨k,hk,hg,rfl⟩ := th_gcd_angle hy hy' ha a0 b0 c0
  obtain ⟨da,db,dc⟩ := th_gcd_dvd a b c
  have hke : k % 2 = 0 := by
    by_contra hn
    have hkd : k%2 = d%2 := by rw [show d%2=1 from th_odd mix]; omega
    have aux (n : ℕ) (hd : d ∣ n) : k*(n/d)%2 = n%2 := by
      rw [Nat.mul_mod,hkd,← Nat.mul_mod,Nat.mul_div_cancel' hd]
    have A := (th_sign hk hg da).2.symm.trans sa
    have B := (th_sign hk hg db).2.symm.trans sb
    have C := (th_sign hk hg dc).2.symm.trans sc
    rw [th_pow,aux _ da] at A
    rw [th_pow,aux _ db] at B
    rw [th_pow,aux _ dc] at C
    split_ifs at A B C <;> first | omega | linarith
  refine ⟨k/2,by omega,by omega,?_⟩
  have heq : (k:ℝ)*π = 2*π*((k/2 : ℕ) : ℝ) := by
    rw [show (k:ℝ) = 2*((k/2:ℕ):ℝ) by exact_mod_cast (show k=2*(k/2) by omega)]
    ring
  rw [heq] at ht
  linear_combination -e * ht + (2-x) * th_esq he

def th_lists (a b c : ℕ) (e : ℝ) : Fin 4 → Set ℝ :=
  ![commonDoubles (Nat.gcd (Nat.gcd a b) c) e,
    pairDoubles a b c e, pairDoubles a c b e, pairDoubles b c a e]

theorem th_disj (ha : 2 ≤ a) (hb : a < b) (hc : b < c) (he : e = 1 ∨ e = -1)
    (i j : Fin 4) (hij : i ≠ j) : Disjoint (th_lists a b c e i) (th_lists a b c e j) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  let t := e*(2-x)
  have code (i : Fin 4) (h : x ∈ th_lists a b c e i) :
      (tp t a = 0 ↔ i ≠ 3) ∧ (tp t b = 0 ↔ i ≠ 2) ∧ (tp t c = 0 ↔ i ≠ 1) := by
    fin_cases i
    · obtain ⟨s,A,B,C⟩ := th_common_in (a:=a) (b:=b) (c:=c) he h
      simp [t,A.1,B.1,C.1]
    · obtain ⟨A,B,C⟩ := th_pair_pattern (a:=a) (b:=b) (c:=c) (by omega) (by omega) he h
      simp [t,A,B,C]
    · obtain ⟨A,C,B⟩ := th_pair_pattern (a:=a) (b:=c) (c:=b) (by omega) (by omega) he h
      simp [t,A,B,C]
    · obtain ⟨B,C,A⟩ := th_pair_pattern (a:=b) (b:=c) (c:=a) (by omega) (by omega) he h
      simp [t,A,B,C]
  obtain ⟨i1,i2,i3⟩ := code i hi
  obtain ⟨j1,j2,j3⟩ := code j hj
  have := i1.symm.trans j1
  have := i2.symm.trans j2
  have := i3.symm.trans j3
  omega

theorem th_union_card (s : Fin 4 → Set ℝ) (hd : ∀ i j, i ≠ j → Disjoint (s i) (s j)) :
    {x | ∃ i, x ∈ s i}.encard = (s 0).encard + (s 1).encard + (s 2).encard + (s 3).encard := by
  have eq : {x | ∃ i, x ∈ s i} = s 0 ∪ s 1 ∪ s 2 ∪ s 3 := by
    ext x
    simp [Fin.exists_fin_succ, or_assoc]
  rw [eq, Set.encard_union_eq, Set.encard_union_eq, Set.encard_union_eq]
  · exact hd _ _ (by decide)
  · exact Disjoint.sup_left (hd _ _ (by decide)) (hd _ _ (by decide))
  · exact Disjoint.sup_left (Disjoint.sup_left (hd _ _ (by decide)) (hd _ _ (by decide)))
      (hd _ _ (by decide))

theorem th_sym {V : Type} [Fintype V] (G : SimpleGraph V) (e : ℝ) :
    (spectralMatrix G e).IsHermitian := by
  classical
  exact (G.isHermitian_degMatrix ℝ).sub ((G.isHermitian_adjMatrix ℝ).smul (k:=e) (by simp [IsSelfAdjoint]))

open scoped Classical in
noncomputable def th_op {V : Type} [Fintype V] (G : SimpleGraph V) (e : ℝ) :=
  Matrix.toEuclideanLin (spectralMatrix G e)

theorem th_alg {V : Type} [Fintype V] (G : SimpleGraph V) (e x : ℝ) :
    eigenMultiplicity G e x = Module.finrank ℝ (Module.End.eigenspace (th_op G e) x) := by
  classical
  have hs : (th_op G e).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr (th_sym G e)
  rw [← hs.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, LinearMap.finrank_maxGenEigenspace_eq]
  unfold th_op
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,Matrix.charpoly_toLin]
  rfl

theorem th_positive {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) (e : ℝ) :
    ∃ x, 0 < eigenMultiplicity G e x := by
  classical
  let i := Classical.arbitrary V
  let H := th_sym G e
  refine ⟨H.eigenvalues i,?_⟩
  unfold eigenMultiplicity
  apply (Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero).mpr
  rw [H.charpoly_eq,Polynomial.IsRoot.def,Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp

def tn (l : Fin 3 → ℕ) (u : Fin 2) (i : Fin 3) :=
  tv l i (if u = 0 then 1 else l i - 1)

theorem tn_eq (hl : ∀ i, 2 ≤ l i) (u : Fin 2) (i : Fin 3) :
    tn l u i = .inr ⟨i,⟨if u = 0 then 0 else l i - 2,by have := hl i; split <;> omega⟩⟩ := by
  have := hl i
  rw [← tvI]
  unfold tn
  congr 1
  simp only
  split <;> omega

theorem tn_term (hl : ∀ i, 2 ≤ l i) (u : Fin 2) [DecidableRel (thetaGraph l).Adj] :
    (thetaGraph l).neighborFinset (.inl u) = {tn l u 0,tn l u 1,tn l u 2} := by
  ext z
  simp only [SimpleGraph.mem_neighborFinset,Finset.mem_insert,Finset.mem_singleton]
  have H (i : Fin 3) : (thetaGraph l).Adj (.inl u) (tn l u i) := by
    rw [tn_eq hl]
    have := hl i
    fin_cases u
    · exact ⟨by simp,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨by simp,Or.inr ⟨rfl,by simp; omega⟩⟩
  constructor
  · intro hz
    rcases z with v|⟨i,j⟩
    · have h1 : ¬ ∃ i, l i = 1 := fun ⟨i,hi⟩ => by have := hl i; omega
      simp [thetaGraph,h1] at hz
    have h : (Sum.inr ⟨i,j⟩ : ThetaVertex l) = tn l u i := by
      rw [tn_eq hl]
      congr 2
      apply Fin.ext
      have := hl i
      rcases hz.2 with ⟨rfl,h⟩|⟨rfl,h⟩ <;> simp <;> omega
    rw [h]
    fin_cases i <;> simp
  · rintro (rfl|rfl|rfl) <;> exact H _

theorem tn_int (hl : ∀ i, 2 ≤ l i) (i : Fin 3) (j : Fin (l i - 1))
    [DecidableRel (thetaGraph l).Adj] :
    (thetaGraph l).neighborFinset (.inr ⟨i,j⟩) = {tv l i j.val, tv l i (j.val+2)} := by
  ext z
  simp only [SimpleGraph.mem_neighborFinset,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hz
    rcases z with v|⟨k,m⟩
    · rcases hz.2 with ⟨rfl,h⟩ | ⟨rfl,h⟩
      · exact Or.inr (by rw [show j.val+2 = l i by omega, tvL i (hl i)])
      · exact Or.inl (by rw [h,tv0])
    · rcases hz.2 with ⟨hi,h⟩ | ⟨hi,h⟩ <;> subst k
      · exact Or.inr (by rw [show j.val+2 = m.val+1 by omega,tvI])
      · exact Or.inl (by rw [← h,tvI])
  · rintro (rfl|rfl) <;> rw [← tvI]
    · exact (tv_edge hl i j.val (by omega)).symm
    · exact tv_edge hl i (j.val+1) (by omega)

theorem tn_ne (i : Fin 3) (j : Fin (l i - 1)) : tv l i j.val ≠ tv l i (j.val+2) := by
  have hj : j.val - 1 < l i - 1 := by omega
  unfold tv
  split_ifs <;> try contradiction
  all_goals try exact fun h => by cases h
  all_goals
    intro h
    have := congrArg (fun x : Σ k, Fin (l k - 1) => x.2.val) (Sum.inr.inj h)
    dsimp at this
    omega

def th_rows (l : Fin 3 → ℕ) (e t : ℝ) (f : ThetaVertex l → ℝ) :=
  (∀ u, f (tn l u 0) + f (tn l u 1) + f (tn l u 2) = (t+e) * f (.inl u)) ∧
  (∀ i n, n+2 ≤ l i → f (tv l i (n+2)) = t*f (tv l i (n+1)) - f (tv l i n))

theorem th_row_iff (hl : ∀ i, 2 ≤ l i) (he : e = 1 ∨ e = -1) (x : ℝ)
    (f : EuclideanSpace ℝ (ThetaVertex l)) :
    f ∈ Module.End.eigenspace (th_op (thetaGraph l) e) x ↔
      th_rows l e (e*(2-x)) f.ofLp := by
  classical
  let G := thetaGraph l
  have eq : f ∈ Module.End.eigenspace (th_op G e) x ↔ ∀ v,
      (G.neighborFinset v).card * f v - e * (∑ z ∈ G.neighborFinset v, f z) = x*f v := by
    rw [Module.End.mem_eigenspace_iff]
    change WithLp.toLp 2 ((spectralMatrix G e).mulVec f.ofLp) = _ ↔ _
    rw [WithLp.ext_iff,funext_iff]
    simp only [spectralMatrix,Matrix.sub_mulVec,Matrix.smul_mulVec,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul,SimpleGraph.degMatrix_mulVec_apply,SimpleGraph.adjMatrix_mulVec_apply,SimpleGraph.card_neighborFinset_eq_degree]
    rfl
  rw [eq]
  have aux (u : Fin 2) :
      (G.neighborFinset (.inl u)).card * f (.inl u) -
        e * (∑ z ∈ G.neighborFinset (.inl u), f z) = x*f (.inl u) ↔
      f (tn l u 0) + f (tn l u 1) + f (tn l u 2) = (e*(2-x)+e) * f (.inl u) := by
    have h (i j : Fin 3) (hij : i ≠ j) : tn l u i ≠ tn l u j := by
      rw [tn_eq hl,tn_eq hl]
      exact fun heq => hij (congrArg Sigma.fst (Sum.inr.inj heq))
    unfold G
    rw [tn_term hl]
    simp [h 0 1 (by decide),h 0 2 (by decide),h 1 2 (by decide)]
    rcases he with rfl|rfl <;> constructor <;> intro h' <;> linarith only [h']
  have aux' (i : Fin 3) (j : Fin (l i - 1)) :
      (G.neighborFinset (.inr ⟨i,j⟩)).card * f (.inr ⟨i,j⟩) -
        e * (∑ z ∈ G.neighborFinset (.inr ⟨i,j⟩), f z) = x*f (.inr ⟨i,j⟩) ↔
      f (tv l i (j.val+2)) = e*(2-x)*f (tv l i (j.val+1)) - f (tv l i j.val) := by
    unfold G
    rw [tn_int hl,tvI]
    simp [tn_ne i j]
    rcases he with rfl|rfl <;> constructor <;> intro h' <;> linarith only [h']
  constructor
  · intro h
    exact ⟨fun u => (aux u).mp (h _),fun i n hn => (aux' i ⟨n,by omega⟩).mp (h _)⟩
  · rintro ⟨h,h'⟩ (u|⟨i,j⟩)
    · exact (aux u).mpr (h u)
    · exact (aux' i j).mpr (h' i _ (by omega))

noncomputable def tf (t u s : ℝ) (n : ℕ) :=
  tp t n * s + (tp t (n+1) - t*tp t n) * u

@[simp] theorem tf_zero (t u s : ℝ) : tf t u s 0 = u := by simp [tf]
@[simp] theorem tf_one (t u s : ℝ) : tf t u s 1 = s := by simp [tf,tp_rec]

theorem tf_rec (t u s : ℝ) (n : ℕ) :
    tf t u s (n+2) = t*tf t u s (n+1) - tf t u s n := by
  unfold tf
  rw [tp_rec t (n+1),tp_rec t n]
  ring

theorem tf_ext {f : ThetaVertex l → ℝ} {t : ℝ} (h : th_rows l e t f)
    (i : Fin 3) (n : ℕ) (hn : n ≤ l i) :
    f (tv l i n) = tf t (f (.inl 0)) (f (tn l 0 i)) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [tf_one]; rfl
  | more n ih ih' =>
    rw [h.2 i n hn,ih (by omega),ih' (by omega),tf_rec]

theorem tf_edge {t u s : ℝ} (n : ℕ) (hn : 1 ≤ n) :
    tf t u s n = tp t n*s - tp t (n-1)*u ∧
    tf t u s (n-1) = tp t (n-1)*s + (tp t n - t*tp t (n-1))*u := by
  cases n with
  | zero => omega
  | succ n => exact ⟨by unfold tf; rw [tp_rec t n, Nat.add_sub_cancel]; ring, rfl⟩

def th_sys (l : Fin 3 → ℕ) (e t u v : ℝ) (s : Fin 3 → ℝ) :=
  (∀ i, v = tf t u (s i) (l i)) ∧
  s 0 + s 1 + s 2 = (t+e)*u ∧
  tf t u (s 0) (l 0-1) + tf t u (s 1) (l 1-1) + tf t u (s 2) (l 2-1) = (t+e)*v

theorem tf_sys (hl : ∀ i, 2 ≤ l i) {f : ThetaVertex l → ℝ} {t : ℝ}
    (h : th_rows l e t f) :
    th_sys l e t (f (.inl 0)) (f (.inl 1)) (fun i => f (tn l 0 i)) := by
  refine ⟨fun i => ?_,h.1 0,?_⟩
  · rw [← tf_ext h i _ le_rfl,tvL i (hl i)]
  · rw [← tf_ext h 0 _ (Nat.sub_le _ _),← tf_ext h 1 _ (Nat.sub_le _ _),
      ← tf_ext h 2 _ (Nat.sub_le _ _)]
    exact h.1 1

theorem tf_build (hl : ∀ i, 2 ≤ l i) {t u v : ℝ} {s : Fin 3 → ℝ}
    (h : th_sys l e t u v s) :
    ∃ f : ThetaVertex l → ℝ, th_rows l e t f ∧
      f (.inl 0) = u ∧ f (.inl 1) = v ∧ ∀ i, f (tn l 0 i) = s i := by
  let f : ThetaVertex l → ℝ := fun z => match z with
    | .inl i => if i = 0 then u else v
    | .inr ⟨i,j⟩ => tf t u (s i) (j.val+1)
  have eq (i : Fin 3) (n : ℕ) (hn : n ≤ l i) : f (tv l i n) = tf t u (s i) n := by
    by_cases h0 : n = 0
    · subst n; rw [tv0,tf_zero]; rfl
    by_cases h1 : n = l i
    · subst n; rw [tvL i (hl i),← h.1]; rfl
    simp [f,tv,h0,show n-1 < l i-1 by omega,show n-1+1=n by omega]
  have h0 (i : Fin 3) : f (tn l 0 i) = s i := (eq i 1 (by have := hl i; omega)).trans (tf_one ..)
  have h1 (i : Fin 3) : f (tn l 1 i) = tf t u (s i) (l i-1) := eq i _ (Nat.sub_le _ _)
  refine ⟨f,⟨?_,?_⟩,rfl,rfl,h0⟩
  · intro i
    fin_cases i
    · change f (tn l 0 0) + f (tn l 0 1) + f (tn l 0 2) = (t+e)*u
      rw [h0,h0,h0]; exact h.2.1
    · change f (tn l 1 0) + f (tn l 1 1) + f (tn l 1 2) = (t+e)*v
      rw [h1,h1,h1]; exact h.2.2
  · intro i n hn
    rw [eq i _ hn,eq i _ (by omega),eq i _ (by omega),tf_rec]

theorem th_proj {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (F : E →ₗ[ℝ] ℝ × ℝ) (hi : Function.Injective F) :
    Module.finrank ℝ E ≤ 2 ∧ (Module.finrank ℝ E = 2 ↔ Function.Surjective F) := by
  have hr : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hu := LinearMap.finrank_le_finrank_of_injective hi
  rw [hr] at hu
  refine ⟨hu,fun h => ?_,fun h => ?_⟩
  · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=F) (h.trans hr.symm)).mp hi
  · exact le_antisymm hu (hr.ge.trans (LinearMap.finrank_le_finrank_of_surjective h))

theorem th_dim (hl : ∀ i, 2 ≤ l i) (he : e = 1 ∨ e = -1) (x t : ℝ) (ht : e*(2-x) = t)
    (p q : ThetaVertex l)
    (hin : ∀ f, th_rows l e t f → f p = 0 → f q = 0 → f (.inl 0) = 0 ∧
      ∀ i, f (tn l 0 i) = 0) :
    let d := eigenMultiplicity (thetaGraph l) e x
    d ≤ 2 ∧ (d = 2 ↔ ∀ a b : ℝ, ∃ f, th_rows l e t f ∧ f p = a ∧ f q = b) := by
  classical
  subst t
  let E := Module.End.eigenspace (th_op (thetaGraph l) e) x
  let F : E →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun z => (z.val p,z.val q)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro z hz
    have h := (th_row_iff hl he x z.val).mp z.property
    obtain ⟨h0,h1⟩ := hin z.val.ofLp h (congrArg Prod.fst hz) (congrArg Prod.snd hz)
    apply Subtype.ext
    rw [WithLp.ext_iff]
    funext v
    obtain ⟨i,n,hn,rfl⟩ := tv_all hl v
    change z.val.ofLp (tv l i n) = 0
    rw [tf_ext h i n hn,h0,h1]
    simp [tf]
  obtain ⟨hu,hs⟩ := th_proj F hi
  rw [th_alg]
  refine ⟨hu,hs.trans ?_⟩
  constructor
  · intro hd a b
    obtain ⟨z,hz⟩ := hd (a,b)
    exact ⟨z.val.ofLp,(th_row_iff hl he x _).mp z.property,congrArg Prod.fst hz,congrArg Prod.snd hz⟩
  · rintro h ⟨a,b⟩
    obtain ⟨f,hf,hp,hq⟩ := h a b
    exact ⟨⟨WithLp.toLp 2 f,(th_row_iff hl he x _).mpr hf⟩,Prod.ext hp hq⟩

theorem th_fin3_add (f : Fin 3 → ℝ) (i j k : Fin 3) (h : i ≠ j) (h' : j ≠ k) (h'' : i ≠ k) :
    f i + f j + f k = f 0 + f 1 + f 2 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring

theorem th_reg_dim (hl : ∀ i, 2 ≤ l i) (he : e = 1 ∨ e = -1) (x t : ℝ) (ht : e*(2-x) = t)
    (hr : ∀ i, tp t (l i) ≠ 0) (hd : 2 ≤ eigenMultiplicity (thetaGraph l) e x) :
    let P := fun i => tp t (l i)
    let R := fun i => tp t (l i-1)
    1/P 0 + 1/P 1 + 1/P 2 = 0 ∧ R 0/P 0 + R 1/P 1 + R 2/P 2 = t+e := by
  have H := th_dim hl he x t ht (.inl 0) (.inl 1) (by
    intro f hf hu hv
    refine ⟨hu,fun i => ?_⟩
    have hh := (tf_sys hl hf).1 i
    rw [hv,hu,tf,mul_zero,add_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (hr i))
  have aux (u v : ℝ) :
      let z := fun i => (v + tp t (l i-1)*u)/tp t (l i)
      z 0 + z 1 + z 2 = (t+e)*u := by
    obtain ⟨f,h,h0,h1⟩ := H.2.mp (le_antisymm H.1 hd) u v
    have A := tf_sys hl h
    rw [h0,h1] at A
    have hh (i : Fin 3) : f (tn l 0 i) = (v+tp t (l i-1)*u)/tp t (l i) := by
      have h2 := A.1 i
      rw [(tf_edge _ (by have := hl i; omega)).1] at h2
      apply (eq_div_iff (hr i)).mpr
      linarith only [h2]
    have B := A.2.1
    simp only [hh] at B
    exact B
  constructor
  · simpa [one_div] using aux 0 1
  · simpa using aux 1 0

variable {t x u v s : ℝ}

def tedge (t : ℝ) (a : ℕ) (u v r : ℝ) := v = tf t u r a

def tri (t e : ℝ) (a b c : ℕ) (u v r s w : ℝ) :=
  tedge t a u v r ∧ tedge t b u v s ∧ tedge t c u v w ∧
  r+s+w=(t+e)*u ∧ tf t u r (a-1) + tf t u s (b-1) + tf t u w (c-1) = (t+e)*v

theorem tri_of (hl : ∀ i, 2 ≤ l i) {f : ThetaVertex l → ℝ} (hf : th_rows l e t f)
    {i j k : Fin 3} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    tri t e (l i) (l j) (l k) (f (.inl 0)) (f (.inl 1))
      (f (tn l 0 i)) (f (tn l 0 j)) (f (tn l 0 k)) := by
  have h := tf_sys hl hf
  exact ⟨h.1 i,h.1 j,h.1 k,
    (th_fin3_add (fun z => f (tn l 0 z)) _ _ _ ij jk ik).trans h.2.1,
    (th_fin3_add (fun z => tf t (f (.inl 0)) (f (tn l 0 z)) (l z-1)) _ _ _ ij jk ik).trans h.2.2⟩

theorem tri_build (hl : ∀ i, 2 ≤ l i) {i j k : Fin 3} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    {r s w : ℝ} (h : tri t e (l i) (l j) (l k) u v r s w) :
    ∃ f, th_rows l e t f ∧ f (.inl 0) = u ∧ f (tn l 0 i) = r ∧ f (tn l 0 j) = s := by
  let z := fun p => if p = i then r else if p = j then s else w
  have zi : z i = r := by simp [z]
  have zj : z j = s := by simp [z,ij.symm]
  have zk : z k = w := by simp [z,ik.symm,jk.symm]
  obtain ⟨A,B,C,D,F⟩ := h
  have hs : th_sys l e t u v z := by
    refine ⟨fun p => ?_,?_,?_⟩
    · rcases (show p = i ∨ p = j ∨ p = k by omega) with rfl|rfl|rfl
      · rw [zi]; exact A
      · rw [zj]; exact B
      · rw [zk]; exact C
    · rw [← th_fin3_add z _ _ _ ij jk ik,zi,zj,zk,D]
    · have heq := th_fin3_add (fun p => tf t u (z p) (l p-1)) _ _ _ ij jk ik
      rw [← heq,zi,zj,zk,F]
  obtain ⟨f,hf,h0,_,hz⟩ := tf_build hl hs
  exact ⟨f,hf,h0,(hz i).trans zi,(hz j).trans zj⟩

theorem tsign_info (ha : 1 ≤ a) (h : tsign t a s) :
    tp t (a-1) = -s ∧ s^2=1 := by
  have inv := tp_inv t a
  rw [h.1,h.2] at inv
  refine ⟨?_,by simpa using inv⟩
  have hr := tp_rec t (a-1)
  rw [show a-1+2=a+1 by omega, Nat.sub_add_cancel ha,h.1,h.2] at hr
  linarith

theorem tsign_val (h : tsign t a s) (u r : ℝ) : tf t u r a = s*u := by
  simp [tf,h.1,h.2]

theorem tsign_last (ha : 1 ≤ a) (h : tsign t a s) (u r : ℝ) :
    tf t u r (a-1) = s*(t*u-r) := by
  rw [(tf_edge a ha).2,h.1,(tsign_info ha h).1]
  ring

theorem tedge_reg (_ha : 1 ≤ a) (h : tp t a ≠ 0) {r : ℝ} (hr : tedge t a u v r)
    (hu : u = 0) (hv : v = 0) : r = 0 := by
  unfold tedge at hr
  rw [hu,hv,tf,mul_zero,add_zero] at hr
  exact (mul_eq_zero.mp hr.symm).resolve_left h

theorem th_sing_one (hl : ∀ i, 2 ≤ l i) (he : e = 1 ∨ e = -1) (ht : e*(2-x) = t)
    {i j k : Fin 3} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (hi : tp t (l i) = 0) (hj : tp t (l j) ≠ 0) (hk : tp t (l k) ≠ 0) :
    eigenMultiplicity (thetaGraph l) e x ≤ 1 := by
  have H := th_dim hl he x t ht (.inl 0) (.inl 0) (by
    intro f hf hu _
    obtain ⟨A,B,C,D,_⟩ := tri_of hl hf ij jk ik
    have hv : f (.inl 1) = 0 := by unfold tedge at A; simpa [tf,hi,hu] using A
    have bj := tedge_reg (by have := hl j; omega) hj B hu hv
    have ck := tedge_reg (by have := hl k; omega) hk C hu hv
    refine ⟨hu,fun p => ?_⟩
    rcases (show p=i ∨ p=j ∨ p=k by omega) with rfl|rfl|rfl
    · simpa [hu,bj,ck] using D
    · exact bj
    · exact ck)
  by_contra! h
  obtain ⟨_,_,h0,h1⟩ := H.2.mp (le_antisymm H.1 h) 0 1
  exact zero_ne_one (h0.symm.trans h1)

theorem th_sing_pair (hl : ∀ i, 2 ≤ l i) (he : e = 1 ∨ e = -1) (ht : e*(2-x) = t)
    {i j k : Fin 3} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (hi : tp t (l i) = 0) (hk : tp t (l k) ≠ 0) :
    let d := eigenMultiplicity (thetaGraph l) e x
    d ≤ 2 ∧ (d = 2 ↔ ∀ u r : ℝ, ∃ v s w, tri t e (l i) (l j) (l k) u v r s w) := by
  have H := th_dim hl he x t ht (.inl 0) (tn l 0 i) (by
    intro f hf hu hr
    obtain ⟨A,B,C,D,_⟩ := tri_of hl hf ij jk ik
    have hv : f (.inl 1) = 0 := by unfold tedge at A; simpa [tf,hi,hu] using A
    have ck := tedge_reg (by have := hl k; omega) hk C hu hv
    refine ⟨hu,fun p => ?_⟩
    rcases (show p=i ∨ p=j ∨ p=k by omega) with rfl|rfl|rfl
    · exact hr
    · simpa [hu,hr,ck] using D
    · exact ck)
  refine ⟨H.1,H.2.trans ?_⟩
  constructor
  · intro h u r
    obtain ⟨f,hf,rfl,rfl⟩ := h u r
    exact ⟨_,_,_,tri_of hl hf ij jk ik⟩
  · intro h u r
    obtain ⟨_,_,_,hh⟩ := h u r
    obtain ⟨f,hf,h0,hr,_⟩ := tri_build hl ij jk ik hh
    exact ⟨f,hf,h0,hr⟩

theorem th_sing_iff {t e : ℝ} (he : e = 1 ∨ e = -1) (ht : t ≠ 2*e)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (A : tp t a = 0) (B : tp t b = 0) (C : tp t c ≠ 0) :
    (∀ u r : ℝ, ∃ v s w, tri t e a b c u v r s w) ↔ th_two t e a b c := by
  constructor
  · intro h
    obtain ⟨v,s,w,U,V,W,L,R⟩ := h 1 0
    have hA : tsign t a v := ⟨A,by unfold tedge at U; simpa [tf,A] using U.symm⟩
    have hB : tsign t b v := ⟨B,by unfold tedge at V; simpa [tf,B] using V.symm⟩
    have hv := (tsign_info ha hA).2
    have hv' : v ≠ 0 := by intro h; simp [h] at hv
    rw [tsign_last ha hA,tsign_last hb hB,(tf_edge c hc).2] at R
    unfold tedge at W
    rw [(tf_edge c hc).1] at W
    have inv := tp_inv t (c-1)
    rw [Nat.sub_add_cancel hc] at inv
    have H : tp t (c-1)*w + (tp t c-t*tp t (c-1))*1 = v*w := by
      apply mul_left_cancel₀ C
      linear_combination inv + v*W - tp t (c-1)*W - hv
    rw [H] at R
    have hw : w = e := by
      apply mul_left_cancel₀ hv'
      linear_combination (R + v*L)/2
    rw [hw] at W
    have h0 : (t-2*e)*tp t (c-1)*tp t c = 0 := by
      linear_combination -inv + hv - (v + tp t c*e - tp t (c-1))*W - tp t c^2 * th_esq he
    have H0 := (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right C)).resolve_left (sub_ne_zero.mpr ht)
    refine ⟨v,hA,hB,H0,?_⟩
    rw [Nat.sub_add_cancel hc]
    rw [H0] at W
    linear_combination -e*W - tp t c * th_esq he
  · rintro ⟨σ,hA,hB,hC⟩ u r
    obtain ⟨z,p⟩ := hC
    rw [Nat.sub_add_cancel hc] at p
    refine ⟨σ*u,t*u-r,e*u,?_,?_,?_,by ring,?_⟩
    · exact (tsign_val hA _ _).symm
    · exact (tsign_val hB _ _).symm
    · unfold tedge
      rw [(tf_edge c hc).1,z,p]
      linear_combination -σ*u*th_esq he
    · rw [tsign_last ha hA,tsign_last hb hB,(tf_edge c hc).2,z,p]
      ring

theorem tp_pos (ht : 2 ≤ t) (n : ℕ) : 0 ≤ tp t n ∧ tp t n < tp t (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [tp_rec]
    exact ⟨by linarith,by nlinarith [ih.1,ih.2]⟩

theorem tp_neg (t : ℝ) (n : ℕ) : tp (-t) n = -((-1)^n)*tp t n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih ih' =>
    rw [tp_rec,tp_rec t,ih,ih',pow_succ,pow_succ]
    ring

theorem tp_angle (ha : 1 ≤ a) (h : tp t a = 0) :
    ∃ y, 0 < y ∧ y < π ∧ t = 2*cos y := by
  have aux (z : ℝ) (hz : tp z a = 0) : z < 2 := by
    by_contra! h'
    have H := tp_pos h' (a-1)
    rw [Nat.sub_add_cancel ha,hz] at H
    exact (not_lt_of_ge H.1) H.2
  have ht := aux t h
  have ht' := aux (-t) (by rw [tp_neg,h,mul_zero])
  refine ⟨Real.arccos (t/2),Real.arccos_pos.mpr (by linarith),Real.arccos_lt_pi.mpr (by linarith),?_⟩
  rw [Real.cos_arccos (by linarith) (by linarith)]
  ring

theorem th_bound (he : e = 1 ∨ e = -1) (ha : 1 ≤ a) (h : tp t a = 0) : t ≠ 2*e := by
  have aux (z : ℝ) (hz : tp z a = 0) : z < 2 := by
    by_contra! h'
    have H := tp_pos h' (a-1)
    rw [Nat.sub_add_cancel ha,hz] at H
    exact (not_lt_of_ge H.1) H.2
  have ht := aux t h
  have ht' := aux (-t) (by rw [tp_neg,h,mul_zero])
  rcases he with rfl|rfl <;> linarith

theorem tri_zero {r w α β γ : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (A : tsign t a α) (B : tsign t b β) (C : tsign t c γ) (ht : t ≠ 2*e)
    (h : tri t e a b c u v r s w) :
    u = 0 ∧ r+s+w = 0 ∧ α*r + β*s + γ*w = 0 := by
  obtain ⟨U,V,W,L,R⟩ := h
  unfold tedge at U V W
  rw [tsign_val A] at U
  rw [tsign_val B] at V
  rw [tsign_val C] at W
  rw [tsign_last ha A,tsign_last hb B,tsign_last hc C] at R
  have hu : u = 0 := by
    by_contra h
    have hα : α ≠ 0 := by
      intro hz
      have := (tsign_info ha A).2
      simp [hz] at this
    rw [mul_right_cancel₀ h (V.symm.trans U),mul_right_cancel₀ h (W.symm.trans U), U] at R
    apply (mul_ne_zero (mul_ne_zero hα h) (sub_ne_zero.mpr ht))
    linear_combination R + α*L
  rw [hu,mul_zero] at L U
  rw [hu,U] at R
  exact ⟨hu,L,by linarith⟩

theorem th_triple (hl : ∀ i, 2 ≤ l i) (he : e = 1 ∨ e = -1) (ht : e*(2-x) = t)
    (hi : tp t (l 0) = 0) (hj : tp t (l 1) = 0) (hk : tp t (l 2) = 0) :
    let d := eigenMultiplicity (thetaGraph l) e x
    d ≤ 2 ∧ (d = 2 ↔ th_three t (l 0) (l 1) (l 2)) := by
  have h1 (i : Fin 3) : 1 ≤ l i := le_trans (by decide) (hl i)
  let z (i : Fin 3) := tp t (l i+1)
  have aux (f) (hf : th_rows l e t f) := tri_zero (h1 0) (h1 1) (h1 2)
    (show tsign t (l 0) (z 0) from ⟨hi,rfl⟩)
    (show tsign t (l 1) (z 1) from ⟨hj,rfl⟩)
    (show tsign t (l 2) (z 2) from ⟨hk,rfl⟩) (th_bound he (h1 0) hi)
    (tri_of hl hf (by decide : (0:Fin 3) ≠ 1) (by decide : (1:Fin 3) ≠ 2) (by decide))
  have H := th_dim hl he x t ht (tn l 0 0) (tn l 0 1) (by
    intro f hf hu hr
    obtain ⟨A,B,C⟩ := aux f hf
    refine ⟨A,fun i => ?_⟩
    fin_cases i
    · exact hu
    · exact hr
    · simpa [hu,hr] using B)
  refine ⟨H.1,H.2.trans ?_⟩
  constructor
  · intro h
    have hz (p q : ℝ) : z 0*p + z 1*q + z 2*(-(p+q)) = 0 := by
      obtain ⟨f,hf,rfl,rfl⟩ := h p q
      obtain ⟨_,B,C⟩ := aux f hf
      linear_combination C - z 2*B
    exact ⟨z 2,⟨hi,show z 0 = z 2 by linarith [hz 1 0]⟩,
      ⟨hj,show z 1 = z 2 by linarith [hz 0 1]⟩,hk,rfl⟩
  · rintro ⟨σ,A,B,C⟩ p q
    have hh : tri t e (l 0) (l 1) (l 2) 0 0 p q (-(p+q)) := by
      unfold tri tedge
      rw [tsign_val A,tsign_val B,tsign_val C,tsign_last (h1 0) A,
        tsign_last (h1 1) B,tsign_last (h1 2) C]
      refine ⟨by ring,by ring,by ring,by ring,by ring⟩
    obtain ⟨f,hf,_,hp,hq⟩ := tri_build hl (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide) hh
    exact ⟨f,hf,hp,hq⟩

noncomputable def tq (t : ℝ) (n : ℕ) := tp t (n-1)/tp t n

theorem tp_gt (ht : 2 ≤ t) {n : ℕ} (hn : 1 ≤ n) : 0 < tp t n := by
  have h := tp_pos ht (n-1)
  rw [Nat.sub_add_cancel hn] at h
  exact h.1.trans_lt h.2

theorem tq_step (ht : 2 ≤ t) {n : ℕ} (hn : 1 ≤ n) :
    (t - tq t n)*tq t (n+1) = 1 := by
  have h := (tp_gt ht hn).ne'
  have h' := (tp_gt ht (show 1 ≤ n+1 by omega)).ne'
  unfold tq
  rw [Nat.add_sub_cancel]
  field_simp
  have H := tp_rec t (n-1)
  rw [Nat.sub_add_cancel hn,show n-1+2=n+1 by omega] at H
  linarith

theorem tq_incr (ht : 2 ≤ t) {m n : ℕ} (hm : 1 ≤ m) (hn : m < n) : tq t m < tq t n := by
  have step (k : ℕ) (hk : 1 ≤ k) : tq t k < tq t (k+1) := by
    unfold tq
    rw [Nat.add_sub_cancel, div_lt_div_iff₀ (tp_gt ht hk) (tp_gt ht (by omega))]
    have H := tp_rec t (k-1)
    have G := tp_inv t (k-1)
    rw [Nat.sub_add_cancel hk,show k-1+2=k+1 by omega] at H
    rw [Nat.sub_add_cancel hk] at G
    rw [H]
    nlinarith only [G]
  induction n, hn using Nat.le_induction with
  | base => exact step m hm
  | succ n h ih => exact ih.trans (step n (by omega))

theorem tq_neg (t : ℝ) {n : ℕ} (hn : 1 ≤ n) : tq (-t) n = -tq t n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  simp only [tq,Nat.succ_sub_one,tp_neg,pow_succ]
  rw [mul_neg_one,neg_neg,neg_mul,neg_div,mul_div_mul_left _ _ (by simp)]

theorem tp_abs (t : ℝ) (n : ℕ) (ht : 2 ≤ t) : |1 / tp (-t) n| = 1/tp t n := by
  rw [tp_neg,abs_div,abs_one,abs_mul,abs_neg,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (tp_pos ht n).1]

theorem th_outside (ha : 2 ≤ a) (hb : a < b) (hc : b < c) (ht : 2 ≤ t)
    (he : e = 1 ∨ e = -1)
    (H : 1/tp (-t) a + 1/tp (-t) b + 1/tp (-t) c = 0)
    (G : tq (-t) a + tq (-t) b + tq (-t) c = -t+e) : False := by
  have M : StrictMono (tp t) := strictMono_nat_of_lt_succ (fun n => (tp_pos ht n).2)
  have pa := tp_gt ht (show 1 ≤ a by omega)
  have pb := tp_gt ht (show 1 ≤ a+1 by omega)
  have h := abs_add_le (1/tp (-t) b) (1/tp (-t) c)
  rw [show 1/tp (-t) b + 1/tp (-t) c = -(1/tp (-t) a) by linarith,
    abs_neg,tp_abs _ _ ht,tp_abs _ _ ht,tp_abs _ _ ht] at h
  have ha' : 1/tp t a ≤ 2/tp t (a+1) := by
    have h1 := one_div_le_one_div_of_le pb (M.monotone hb)
    have h2 := one_div_le_one_div_of_le pb (M.monotone (hb.trans hc))
    rw [show (2:ℝ) = 1+1 by norm_num,add_div]
    exact h.trans (add_le_add h1 h2)
  have hh : 1/2 ≤ tq t (a+1) := by
    rw [div_le_div_iff₀ pa pb] at ha'
    rw [tq,Nat.add_sub_cancel,le_div_iff₀ pb]
    linarith
  have hh' : t-tq t a ≤ 2 := by
    have := tq_step ht (show 1 ≤ a by omega)
    nlinarith
  rw [tq_neg t (n:=a) (by omega),tq_neg t (n:=b) (by omega),tq_neg t (n:=c) (by omega)] at G
  have h1 : tq t (a+1) ≤ tq t b := by
    rcases (show a+1 ≤ b from hb).eq_or_lt with h|h
    · rw [h]
    exact (tq_incr ht (by omega) h).le
  have h2 := tq_incr ht (show 1 ≤ b by omega) hc
  have lt1 (n : ℕ) (hn : 1 ≤ n) : tq t n < 1 :=
    (div_lt_one (tp_gt ht hn)).mpr (M (by omega))
  rcases he with rfl|rfl
  · linarith
  · linarith [lt1 b (by omega),lt1 c (by omega),lt1 a (by omega)]

noncomputable def cp {F : Type} [Field F] (t : F) : ℕ → F
  | 0 => 0
  | 1 => 1
  | n+2 => t*cp t (n+1) - cp t n

def creg {F : Type} [Field F] (a b c : ℕ) (e t : F) :=
  cp t a ≠ 0 ∧ cp t b ≠ 0 ∧ cp t c ≠ 0 ∧
  1/cp t a + 1/cp t b + 1/cp t c = 0 ∧
  cp t (a-1)/cp t a + cp t (b-1)/cp t b + cp t (c-1)/cp t c = t+e

theorem cp_map {F L : Type} [Field F] [Field L] (f : F →+* L) (t : F) (n : ℕ) :
    cp (f t) n = f (cp t n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cp]
  | one => simp [cp]
  | more n ih ih' => rw [cp,cp,map_sub,map_mul,ih,ih']

theorem creg_map {F L : Type} [Field F] [Field L] (f : F →+* L) (e t : F) :
    creg a b c (f e) (f t) ↔ creg a b c e t := by
  simp only [creg,cp_map,← map_one f,← map_div₀,← map_add,← map_zero f,
    ne_eq,f.injective.eq_iff]

theorem cp_real (t : ℝ) (n : ℕ) : cp t n = tp t n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cp]
  | one => simp [cp]
  | more n ih ih' => rw [cp,tp_rec,ih,ih']

theorem cp_im (z : ℂ) (n : ℕ) : z.im * (cp z (n-1)/cp z n).im ≤ 0 := by
  have aux (n : ℕ) : z.im * (cp z n * (star (cp z (n+1)))).im ≤ 0 := by
    induction n with
    | zero => simp [cp]
    | succ n ih =>
      rw [cp]
      simp only [Complex.star_def,Complex.mul_im,Complex.conj_re,Complex.conj_im,
        Complex.sub_re,Complex.sub_im,Complex.mul_re] at ih ⊢
      nlinarith only [ih,sq_nonneg (z.im*(cp z (n+1)).re),sq_nonneg (z.im*(cp z (n+1)).im)]
  cases n with
  | zero => simp [cp]
  | succ n =>
    have h := aux n
    simp only [Complex.star_def, Complex.mul_im,Complex.conj_re,Complex.conj_im] at h
    rw [Nat.succ_sub_one,Complex.div_im,← sub_div,← mul_div_assoc]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Complex.normSq_nonneg _)

theorem creg_real {z : ℂ} (h : creg a b c (e:ℂ) z) :
    ∃ r : ℝ, z = r ∧ creg a b c e r := by
  have h1 := congrArg Complex.im h.2.2.2.2
  simp only [Complex.add_im,Complex.ofReal_im,add_zero] at h1
  have hz : z.im = 0 := by
    have h2 := congrArg (z.im * ·) h1
    nlinarith [cp_im z a,cp_im z b,cp_im z c]
  have he : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hz]
  refine ⟨z.re,he,(creg_map Complex.ofRealHom e z.re).mp ?_⟩
  exact he ▸ h

theorem creg_interval (ha : 2 ≤ a) (hb : a < b) (hc : b < c) (he : e = 1 ∨ e = -1)
    (h : creg a b c e t) : -2 < t ∧ t < 2 := by
  simp only [creg,cp_real] at h
  obtain ⟨_,_,_,H,G⟩ := h
  constructor
  · by_contra! h
    apply th_outside ha hb hc (show 2 ≤ -t by linarith) he
    · simpa using H
    · simpa [tq] using G
  · by_contra! h
    have A := tp_gt h (show 1 ≤ a by omega)
    have B := tp_gt h (show 1 ≤ b by omega)
    have C := tp_gt h (show 1 ≤ c by omega)
    exact (ne_of_gt (show 0 < 1/tp t a + 1/tp t b + 1/tp t c by positivity)) H

theorem cp_z {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    cp (z + z⁻¹) n * (z-z⁻¹) = z^n - (z^n)⁻¹ := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cp]
  | one => simp [cp]
  | more n ih ih' =>
    rw [cp,sub_mul,mul_assoc,ih,ih',pow_succ,pow_succ]
    field_simp
    ring

theorem cp_z' {z : ℂ} (hz : z ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    cp (z+z⁻¹) (n-1) - z⁻¹ * cp (z+z⁻¹) n = -(z^n)⁻¹ := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [Nat.succ_sub_one]
  clear hn
  induction m with
  | zero => simp [cp]
  | succ m ih =>
    rw [cp,pow_succ,mul_inv]
    rw [pow_succ, mul_inv] at ih
    have h : z⁻¹*z=1 := inv_mul_cancel₀ hz
    linear_combination z⁻¹ * ih - cp (z+z⁻¹) (m+1)*h

theorem cp_nsq {z : ℂ} (hz : z ≠ 0) (hne : z-z⁻¹ ≠ 0) {n : ℕ}
    (hp : cp (z+z⁻¹) n ≠ 0) : z^n * z^n ≠ 1 := by
  intro h
  apply mul_ne_zero hp hne
  rw [cp_z hz,sub_eq_zero]
  exact eq_inv_of_mul_eq_one_left h

variable {z E : ℂ}

theorem cp_frac (hz : z ≠ 0) {n : ℕ} (hn : 1 ≤ n) (hp : cp (z+z⁻¹) n ≠ 0)
    (d : ℂ) (hd : d^2 = 1) :
    (cp (z+z⁻¹) (n-1) / cp (z+z⁻¹) n + d*(1/cp (z+z⁻¹) n) - z⁻¹) *
      (z^n+d) = d*(z-z⁻¹) := by
  apply mul_right_cancel₀ hp
  rw [mul_right_comm,sub_mul,add_mul,div_mul_cancel₀ _ hp,mul_assoc d,
    div_mul_cancel₀ _ hp,mul_one,mul_assoc d,mul_comm (z-z⁻¹),cp_z hz]
  have h := cp_z' hz n hn
  have hi := inv_mul_cancel₀ (pow_ne_zero n hz)
  linear_combination (z^n+d)*h + hd - hi

theorem cp_clear {A B C x y w S D d : ℂ}
    (h : x+y+w = S) (h1 : x*(A+d) = D) (h2 : y*(B+d) = D) (h3 : w*(C+d) = D) :
    S*((A+d)*(B+d)*(C+d)) =
    D*((B+d)*(C+d)+(A+d)*(C+d)+(A+d)*(B+d)) := by
  rw [← h]
  linear_combination (B+d)*(C+d)*h1 + (A+d)*(C+d)*h2 + (A+d)*(B+d)*h3

theorem cp_sparse_aux {A B C S D : ℂ}
    (h : ∀ d : ℂ, d^2=1 → S*((A+d)*(B+d)*(C+d)) =
      d*D*((B+d)*(C+d)+(A+d)*(C+d)+(A+d)*(B+d))) :
    (S-D)*(A*B+A*C+B*C+1) = 2*D := by
  linear_combination (h 1 (by norm_num) - h (-1) (by norm_num))/2

theorem cp_sparse (ha : 2 ≤ a) (hb : a < b) (hc : b < c) (he : E^2 = 1)
    (hz : z ≠ 0) (hne : z-z⁻¹ ≠ 0) (h : creg a b c E (z+z⁻¹)) :
    z^a*z^b + z^a*z^c + z^b*z^c = 1+2*E*z := by
  obtain ⟨ha',hb',hc',H,G⟩ := h
  have eq : (z-2*z⁻¹+E-(z-z⁻¹))*(z^a*z^b+z^a*z^c+z^b*z^c+1) = 2*(z-z⁻¹) := by
    apply cp_sparse_aux
    intro d hd
    refine cp_clear ?_ (cp_frac hz (by omega : 1 ≤ a) ha' d hd)
      (cp_frac hz (by omega : 1 ≤ b) hb' d hd) (cp_frac hz (by omega : 1 ≤ c) hc' d hd)
    linear_combination G + d*H
  have h1 : z-2*z⁻¹+E-(z-z⁻¹) ≠ 0 := by
    intro h'
    have hE : E = z⁻¹ := by linear_combination h'
    apply hne
    rw [hE] at he
    linear_combination -z*he + z⁻¹*(mul_inv_cancel₀ hz)
  apply mul_left_cancel₀ h1
  linear_combination eq - 2*z*he + 2*E*(mul_inv_cancel₀ hz)

open Polynomial in
theorem cp_int {F : Type} [Field F] [CharZero F] {Z D : F}
    (ha : 2 ≤ a) (hb : a < b) (hc : b < c) (he : D = 1 ∨ D = -1)
    (h : Z^a*Z^b + Z^a*Z^c + Z^b*Z^c = 1+2*D*Z) : IsIntegral ℤ Z := by
  obtain ⟨d,hd⟩ : ∃ d : ℤ, (d : F) = D := by
    rcases he with rfl|rfl
    · exact ⟨1,by simp⟩
    · exact ⟨-1,by simp⟩
  let p : ℤ[X] := X^(a+b) + X^(a+c) - (1+2*C d*X)
  have hp : p.natDegree ≤ a+c := by
    unfold p
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_add_le _ _).trans (by simp; omega)
    · apply (natDegree_add_le _ _).trans
      apply max_le
      · simp
      · apply (natDegree_mul_le).trans
        apply (Nat.add_le_add_right (natDegree_mul_le) _).trans
        simp
        omega
  refine ⟨X^(b+c)+p,monic_X_pow_add (degree_le_natDegree.trans_lt ?_),?_⟩
  · exact_mod_cast (show p.natDegree < b+c by omega)
  · simp only [p,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,eval₂_one,eval₂_ofNat,pow_add,show algebraMap ℤ F d = D from hd]
    linear_combination h

theorem cp_unit (ha : 2 ≤ a) (hb : a < b) (hc : b < c) (he : E = 1 ∨ E = -1)
    (hz : z ≠ 0) (h : creg a b c E (z+z⁻¹)) : ‖z‖ = 1 := by
  obtain ⟨e,he',rfl⟩ : ∃ e : ℝ, (e=1 ∨ e= -1) ∧ E = ↑e := by
    rcases he with rfl|rfl
    · exact ⟨1,Or.inl rfl,by simp⟩
    · exact ⟨-1,Or.inr rfl,by simp⟩
  obtain ⟨r,hr,H⟩ := creg_real h
  obtain ⟨hl,hu⟩ := creg_interval ha hb hc he' H
  have hr' := congrArg Complex.im hr
  rw [Complex.add_im,Complex.inv_im,Complex.ofReal_im] at hr'
  have hi : z.im ≠ 0 := by
    intro hi
    have h1 : z = ↑z.re := Complex.ext rfl (by simp [hi])
    rw [h1,← Complex.ofReal_inv,← Complex.ofReal_add,Complex.ofReal_inj] at hr
    have zn : z.re ≠ 0 := by intro h'; simp [h'] at h1; contradiction
    have hh := inv_mul_cancel₀ zn
    rcases lt_or_gt_of_ne zn with hn|hn
    · nlinarith [congrArg (· * z.re) hr, sq_nonneg (z.re+1)]
    · nlinarith [congrArg (· * z.re) hr, sq_nonneg (z.re-1)]
  have hn : Complex.normSq z ≠ 0 := (Complex.normSq_pos.mpr hz).ne'
  have h1 : Complex.normSq z = 1 := by
    field_simp at hr'
    apply mul_left_cancel₀ hi
    linarith
  rw [Complex.normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg z]

theorem cp_cube (he : E^2=1) (h : z+z⁻¹ = -E) (hz : z ≠ 0) :
    z^3 = E := by
  have hh : z^2+E*z+1=0 := by
    linear_combination z*h - mul_inv_cancel₀ hz
  linear_combination (z-E)*hh + z*he

theorem cp_not6 (he : E^2=1) (hz : z ≠ 0) (hne : z-z⁻¹ ≠ 0)
    (h : creg a b c E (z+z⁻¹)) : z+z⁻¹ ≠ -E := by
  intro ht
  have h3 := cp_cube he ht hz
  have aux (n : ℕ) : cp (z+z⁻¹) n = 0 ∨ cp (z+z⁻¹) n = 1 ∨ cp (z+z⁻¹) n = -1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 3
      · interval_cases n
        · simp [cp]
        · simp [cp]
        · rcases sq_eq_one_iff.mp he with rfl|rfl <;> norm_num [cp,ht]
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
      have eq : cp (z+z⁻¹) (3+m) = E*cp (z+z⁻¹) m := by
        apply mul_right_cancel₀ hne
        rw [mul_assoc,cp_z hz,cp_z hz,pow_add,h3,mul_inv,
          show E⁻¹=E from inv_eq_of_mul_eq_one_right (by simpa [sq] using he)]
        ring
      rw [eq]
      rcases ih m (by omega) with h|h|h <;> rw [h] <;>
        rcases sq_eq_one_iff.mp he with rfl|rfl <;> norm_num
  obtain ⟨A,B,C,H,_⟩ := h
  rcases (aux a).resolve_left A with ha|ha <;> rcases (aux b).resolve_left B with hb|hb <;>
    rcases (aux c).resolve_left C with hc|hc <;> norm_num [ha,hb,hc] at H

theorem cp_amgm {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a+b+c+d=4) (hn : d ≠ 1) : a*b*c*d < 1 := by
  by_contra! h
  have h1 : 2 ≤ a*b+c*d := by
    have := mul_nonneg ha hb
    have := mul_nonneg hc hd
    nlinarith [sq_nonneg (a*b-c*d)]
  have h2 : 4 ≤ (a+b)*(c+d) := by
    have ab : 4*(a*b) ≤ (a+b)^2 := by nlinarith [sq_nonneg (a-b)]
    have cd : 4*(c*d) ≤ (c+d)^2 := by nlinarith [sq_nonneg (c-d)]
    have h3 : 16 ≤ ((a+b)*(c+d))^2 := by
      rw [mul_pow]
      exact le_trans (by nlinarith only [h] : (16:ℝ) ≤ 4*(a*b)*(4*(c*d)))
        (mul_le_mul ab cd (by positivity) (sq_nonneg _))
    nlinarith only [h3,mul_nonneg (add_nonneg ha hb) (add_nonneg hc hd)]
  have h3 : a+b = c+d := by nlinarith [congrArg (· ^ 2) hs,sq_nonneg (a+b-(c+d))]
  have h4 : c+d=2 := by linarith
  have h5 : a+b=2 := by linarith
  apply hn
  nlinarith [sq_nonneg (a-b),sq_nonneg (c-d),congrArg (· ^ 2) h4,congrArg (· ^ 2) h5]

theorem cp_norm {A B C D : ℂ} (ha : ‖A‖=1) (hb : ‖B‖=1) (hc : ‖C‖=1) (hd : ‖D‖=1)
    (hs : A+B+C+D=2) (hn : D.re ≠ 1/2) :
    ‖(A-1)*(B-1)*(C-1)*(D-1)‖ < 1 := by
  have aux (z : ℂ) (h : ‖z‖=1) : ‖z-1‖^2 = 2-2*z.re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub,Complex.normSq_eq_norm_sq,h]
    simp; ring
  have h := congrArg Complex.re hs
  simp only [Complex.add_re,Complex.re_ofNat] at h
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
  rw [norm_mul,norm_mul,norm_mul,mul_pow,mul_pow,mul_pow,one_pow]
  apply cp_amgm (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
  · rw [aux _ ha,aux _ hb,aux _ hc,aux _ hd]; linarith
  · rw [aux _ hd]; intro e; apply hn; linarith

noncomputable def cp_product {F : Type} [Field F] (a b c : ℕ) (E z : F) :=
  (E*z⁻¹*(z^a*z^b)-1)*(E*z⁻¹*(z^a*z^c)-1)*(E*z⁻¹*(z^b*z^c)-1)*(-E*z⁻¹-1)

theorem cp_small (ha : 2 ≤ a) (hb : a < b) (hc : b < c)
    (he : E = 1 ∨ E = -1) (hz : z ≠ 0) (hne : z-z⁻¹ ≠ 0)
    (h : creg a b c E (z+z⁻¹)) : ‖cp_product a b c E z‖ < 1 := by
  have hE := sq_eq_one_iff.mpr he
  have hu := cp_unit ha hb hc he hz h
  have hu' : ‖E‖ = 1 := by rcases he with rfl | rfl <;> simp
  have hs := cp_sparse ha hb hc hE hz hne h
  unfold cp_product
  apply cp_norm <;> try simp only [norm_mul,norm_inv,norm_pow,norm_neg,hu,hu',one_pow,inv_one,one_mul]
  · linear_combination E*z⁻¹*hs + 2*z*z⁻¹*hE + 2*mul_inv_cancel₀ hz
  · intro hh
    apply cp_not6 hE hz hne h
    have h1 : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq,hu,one_pow]
    apply Complex.ext <;> rcases he with rfl|rfl <;>
      simp [Complex.inv_re,Complex.inv_im,h1] at hh ⊢ <;> linarith

theorem cp_factor {A B C : ℂ} (hz : z ≠ 0) (he : E^2 = 1) (hp : 1+E*z ≠ 0)
    (h : A*B+A*C+B*C = 1+2*E*z) (h' : A+B+C = (1+2*E*z⁻¹)*(A*B*C))
    (hc : C*C ≠ 1) : E*z⁻¹*(A*B)-1 ≠ 0 := by
  intro eq
  have hab : A*B = E*z := by
    have H := sub_eq_zero.mp eq
    linear_combination E*z*H - z*z⁻¹*A*B*he - A*B*(mul_inv_cancel₀ hz)
  rw [hab] at h h'
  have aux : A+B = (1+E*z)*C := by
    linear_combination h' + 2*C*z*z⁻¹*he + 2*C*(mul_inv_cancel₀ hz)
  apply hc
  apply mul_left_cancel₀ hp
  linear_combination h - C*aux

theorem cp_nonzero (ha : 2 ≤ a) (hb : a < b) (hc : b < c)
    (he : E^2 = 1) (hz : z ≠ 0) (hne : z-z⁻¹ ≠ 0)
    (h : creg a b c E (z+z⁻¹)) : cp_product a b c E z ≠ 0 := by
  have hp : 1+E*z ≠ 0 := by
    intro hh
    have h1 : z = -E := by linear_combination E*hh - z*he
    apply hne
    rw [sub_eq_zero]
    exact eq_inv_of_mul_eq_one_left (by rw [h1,neg_mul_neg,← sq,he])
  have hp' : -E*z⁻¹-1 ≠ 0 := by
    intro hh
    apply hp
    linear_combination -E*z*hh - z*z⁻¹*he - mul_inv_cancel₀ hz
  have H := cp_sparse ha hb hc he hz hne h
  have H' := cp_sparse ha hb hc he (inv_ne_zero hz)
    (by rw [inv_inv]; exact sub_ne_zero.mpr (sub_ne_zero.mp hne).symm)
    (by rw [inv_inv,add_comm]; exact h)
  have G : z^a+z^b+z^c = (1+2*E*z⁻¹)*(z^a*z^b*z^c) := by
    rw [← H',inv_pow,inv_pow,inv_pow]
    field_simp
    ring
  unfold cp_product
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero
    (cp_factor hz he hp H G (cp_nsq hz hne h.2.2.1)) ?_) ?_) hp'
  · apply cp_factor hz he hp _ _ (cp_nsq hz hne h.2.1)
    · linear_combination H
    · linear_combination G
  · apply cp_factor hz he hp _ _ (cp_nsq hz hne h.1)
    · linear_combination H
    · linear_combination G

theorem cp_prod_int {F : Type} [Field F] {E z : F} (he : E = 1 ∨ E = -1)
    (hz : IsIntegral ℤ z) (hi : IsIntegral ℤ z⁻¹) : IsIntegral ℤ (cp_product a b c E z) := by
  have hone : IsIntegral ℤ (1:F) := isIntegral_one
  have hE : IsIntegral ℤ E := by rcases he with rfl|rfl; exact hone; exact hone.neg
  have aux (m n : ℕ) := ((hE.mul hi).mul ((hz.pow m).mul (hz.pow n))).sub hone
  exact (((aux a b).mul (aux a c)).mul (aux b c)).mul ((hE.neg.mul hi).sub hone)

theorem cp_contra (ha : 2 ≤ a) (hb : a < b) (hc : b < c)
    (he : E = 1 ∨ E = -1) (hz : z ≠ 0) (hne : z-z⁻¹ ≠ 0)
    (h : creg a b c E (z+z⁻¹)) : False := by
  classical
  have hE := sq_eq_one_iff.mpr he
  have H := cp_sparse ha hb hc hE hz hne h
  have H' := cp_sparse ha hb hc hE (inv_ne_zero hz)
    (by rw [inv_inv]; exact sub_ne_zero.mpr (sub_ne_zero.mp hne).symm)
    (by rw [inv_inv,add_comm]; exact h)
  have hZ := cp_int ha hb hc he H
  let K := IntermediateField.adjoin ℚ ({z} : Set ℂ)
  let : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional (hZ.tower_top (A:=ℚ))
  let : NumberField K := NumberField.of_module_finite ℚ K
  let Z : K := ⟨z,IntermediateField.mem_adjoin_simple_self _ _⟩
  let f : K →+* ℂ := K.val.toRingHom
  obtain ⟨D,hD,hDE⟩ : ∃ D : K, (D=1 ∨ D= -1) ∧ f D = E := by
    rcases he with rfl|rfl
    · exact ⟨1,Or.inl rfl,map_one _⟩
    · exact ⟨-1,Or.inr rfl,by simp⟩
  have fZ : f Z = z := rfl
  have hi : IsIntegral ℤ Z := by
    apply cp_int ha hb hc hD
    apply f.injective
    simp only [map_add,map_mul,map_pow,map_one,map_ofNat,fZ,hDE]
    exact H
  have hj : IsIntegral ℤ Z⁻¹ := by
    apply cp_int ha hb hc hD
    apply f.injective
    simp only [map_add,map_mul,map_pow,map_one,map_ofNat,map_inv₀,fZ,hDE]
    exact H'
  let P : NumberField.RingOfIntegers K := ⟨cp_product a b c D Z,cp_prod_int hD hi hj⟩
  have h0 : P ≠ 0 := by
    intro hp
    have h' := congrArg (fun x : NumberField.RingOfIntegers K => f (x : K)) hp
    apply cp_nonzero ha hb hc hE hz hne h
    simpa [P,cp_product,hDE,fZ] using h'
  obtain ⟨σ,hσ⟩ := NumberField.exists_conjugate_one_le_norm h0
  have hs : σ D = 1 ∨ σ D = -1 := by rcases hD with hd|hd <;> simp [hd]
  have hz' : σ Z ≠ 0 := by
    rw [map_ne_zero_iff σ σ.injective]
    intro hj
    apply hz
    rw [← fZ,hj,map_zero]
  have hn : σ Z - (σ Z)⁻¹ ≠ 0 := by
    rw [← map_inv₀,← map_sub]
    intro hj
    have hk := σ.injective (hj.trans (map_zero σ).symm)
    apply hne
    simpa [fZ] using congrArg f hk
  have hh : creg a b c (σ D) (σ Z+(σ Z)⁻¹) := by
    rw [← map_inv₀,← map_add,creg_map,← creg_map f]
    rw [hDE,map_add,map_inv₀,fZ]; exact h
  apply (cp_small ha hb hc hs hz' hn hh).not_ge
  simpa [P,cp_product] using hσ

theorem creg_impossible (ha : 2 ≤ a) (hb : a < b) (hc : b < c)
    (he : e = 1 ∨ e = -1) (h : creg a b c e t) : False := by
  obtain ⟨hl,hu⟩ := creg_interval ha hb hc he h
  let y := Real.arccos (t/2)
  let z := Complex.exp (y*Complex.I)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hy : cos y = t/2 := Real.cos_arccos (by linarith) (by linarith)
  have ht : z+z⁻¹ = (t:ℂ) := by
    unfold z
    rw [← Complex.exp_neg,← neg_mul,Complex.exp_mul_I,Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg,← Complex.ofReal_cos,hy]
    push_cast
    ring
  have hn : z-z⁻¹ ≠ 0 := by
    intro eq
    have h1 := sub_eq_zero.mp eq
    have h2 : z^2 = 1 := by rw [sq,← mul_inv_cancel₀ hz]; exact congrArg (z * ·) h1
    rw [← h1] at ht
    rcases sq_eq_one_iff.mp h2 with h2|h2 <;> rw [h2] at ht <;>
      have H := congrArg Complex.re ht <;> simp at H <;> linarith
  have hE : (e:ℂ)=1 ∨ (e:ℂ)= -1 := by rcases he with rfl|rfl <;> simp
  exact cp_contra ha hb hc hE hz hn (by rw [ht]; exact (creg_map Complex.ofRealHom e t).mpr h)

theorem th_reg (ha : 2 ≤ a) (hb : a < b) (hc : b < c)
    (he : e = 1 ∨ e = -1) (ht : e*(2-x) = t)
    (A : tp t a ≠ 0) (B : tp t b ≠ 0) (C : tp t c ≠ 0) :
    eigenMultiplicity (thetaGraph (thetaLengths a b c)) e x ≤ 1 := by
  by_contra! h
  have H := th_reg_dim (th_len ha hb hc) he x t ht (by
    intro i; fin_cases i <;> simp [thetaLengths,A,B,C]) h
  apply creg_impossible ha hb hc he (t:=t)
  simp only [creg,cp_real]
  exact ⟨A,B,C,H⟩

theorem th_class_pair (hl : ∀ i, 2 ≤ l i) (he : e = 1 ∨ e = -1) (ht : e*(2-x) = t)
    {i j k : Fin 3} (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (hi : tp t (l i) = 0) (hj : tp t (l j) = 0) (hk : tp t (l k) ≠ 0) :
    let d := eigenMultiplicity (thetaGraph l) e x
    d ≤ 2 ∧ (d = 2 ↔ x ∈ pairDoubles (l i) (l j) (l k) e) := by
  have h1 (p : Fin 3) : 1 ≤ l p := le_trans (by decide) (hl p)
  obtain ⟨H,H'⟩ := th_sing_pair hl he ht ij jk ik hi hk
  rw [th_sing_iff he (th_bound he (h1 i) hi) (h1 i) (h1 j) (h1 k) hi hj hk] at H'
  obtain ⟨y,hy,hy',ht'⟩ := tp_angle (h1 i) hi
  refine ⟨H,H'.trans ⟨fun h => ?_,fun h => ?_⟩⟩
  · apply th_pair_out (h1 i) he hy hy' (ht.trans ht')
    rwa [ht]
  · rw [← ht]
    exact th_pair_in (h1 i) he h

theorem th_class_common (ha : 2 ≤ a) (hb : a < b) (hc : b < c)
    (mix : a%2 ≠ b%2 ∨ a%2 ≠ c%2) (he : e = 1 ∨ e = -1) (ht : e*(2-x) = t)
    (hi : tp t a = 0) (hj : tp t b = 0) (hk : tp t c = 0) :
    let d := eigenMultiplicity (thetaGraph (thetaLengths a b c)) e x
    d ≤ 2 ∧ (d = 2 ↔ x ∈ commonDoubles (Nat.gcd (Nat.gcd a b) c) e) := by
  obtain ⟨H,H'⟩ := th_triple (th_len ha hb hc) he ht hi hj hk
  obtain ⟨y,hy,hy',ht'⟩ := tp_angle (by omega : 1 ≤ a) hi
  refine ⟨H,H'.trans ⟨fun h => ?_,fun h => ?_⟩⟩
  · apply th_common_out (by omega) he mix hy hy' (ht.trans ht')
    rw [ht]; exact h
  · rw [← ht]
    exact th_common_in he h

theorem th_list_double (ha : 2 ≤ a) (hb : a < b) (hc : b < c)
    (mix : a%2 ≠ b%2 ∨ a%2 ≠ c%2) (he : e = 1 ∨ e = -1)
    (h : ∃ i, x ∈ th_lists a b c e i) :
    eigenMultiplicity (thetaGraph (thetaLengths a b c)) e x = 2 := by
  obtain ⟨i,h⟩ := h
  have hl := th_len ha hb hc
  fin_cases i
  · obtain ⟨_,A,B,C⟩ := th_common_in (a:=a) (b:=b) (c:=c) he h
    exact (th_class_common ha hb hc mix he (x:=x) rfl A.1 B.1 C.1).2.mpr h
  · obtain ⟨A,B,C⟩ := th_pair_pattern (a:=a) (b:=b) (c:=c) (by omega) (by omega) he h
    exact (th_class_pair hl he (x:=x) rfl (i:=0) (j:=1) (k:=2)
      (by decide) (by decide) (by decide) A B C).2.mpr h
  · obtain ⟨A,B,C⟩ := th_pair_pattern (a:=a) (b:=c) (c:=b) (by omega) (by omega) he h
    exact (th_class_pair hl he (x:=x) rfl (i:=0) (j:=2) (k:=1)
      (by decide) (by decide) (by decide) A B C).2.mpr h
  · obtain ⟨A,B,C⟩ := th_pair_pattern (a:=b) (b:=c) (c:=a) (by omega) (by omega) he h
    exact (th_class_pair hl he (x:=x) rfl (i:=1) (j:=2) (k:=0)
      (by decide) (by decide) (by decide) A B C).2.mpr h

theorem th_simple (ha : 2 ≤ a) (hb : a < b) (hc : b < c)
    (mix : a%2 ≠ b%2 ∨ a%2 ≠ c%2) (he : e = 1 ∨ e = -1)
    (h : ∀ i, x ∉ th_lists a b c e i) :
    eigenMultiplicity (thetaGraph (thetaLengths a b c)) e x ≤ 1 := by
  have hl := th_len ha hb hc
  let t := e*(2-x)
  have aux (i : Fin 4) {d : ℕ} (H : d ≤ 2 ∧ (d = 2 ↔ x ∈ th_lists a b c e i)) : d ≤ 1 := by
    have := mt H.2.mp (h i)
    omega
  by_cases A : tp t a = 0 <;> by_cases B : tp t b = 0 <;> by_cases C : tp t c = 0
  · exact aux 0 (th_class_common ha hb hc mix he rfl A B C)
  · exact aux 1 (th_class_pair hl he (x:=x) rfl (i:=0) (j:=1) (k:=2)
      (by decide) (by decide) (by decide) A B C)
  · exact aux 2 (th_class_pair hl he (x:=x) rfl (i:=0) (j:=2) (k:=1)
      (by decide) (by decide) (by decide) A C B)
  · exact th_sing_one hl he rfl (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide) A B C
  · exact aux 3 (th_class_pair hl he (x:=x) rfl (i:=1) (j:=2) (k:=0)
      (by decide) (by decide) (by decide) B C A)
  · exact th_sing_one hl he rfl (i:=1) (j:=0) (k:=2) (by decide) (by decide) (by decide) B A C
  · exact th_sing_one hl he rfl (i:=2) (j:=0) (k:=1) (by decide) (by decide) (by decide) C A B
  · exact th_reg ha hb hc he rfl A B C

theorem th_max {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) (e : ℝ) (n : ℕ)
    (hc : {x | eigenMultiplicity G e x = 2}.encard = ↑n)
    (hu : ∀ x, eigenMultiplicity G e x ≤ 2) :
    maxMultiplicity G e = if 0 < n then 2 else 1 := by
  let f := eigenMultiplicity G e
  have hb : BddAbove (Set.range f) := ⟨2,by rintro _ ⟨x,rfl⟩; exact hu x⟩
  obtain ⟨x,hx⟩ := th_positive G e
  have h1 : 1 ≤ maxMultiplicity G e := le_trans hx (le_csSup hb (Set.mem_range_self x))
  obtain ⟨z,hz⟩ := Nat.sSup_mem (Set.range_nonempty f) hb
  change eigenMultiplicity G e z = maxMultiplicity G e at hz
  have h2 := hu z
  split
  · rename_i hn
    have h : {x | eigenMultiplicity G e x = 2}.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, Set.encard_empty] at hc
      exact (Nat.ne_of_gt hn) (by exact_mod_cast hc.symm)
    obtain ⟨w,hw⟩ := h
    change eigenMultiplicity G e w = 2 at hw
    have hh : eigenMultiplicity G e w ≤ maxMultiplicity G e :=
      le_csSup hb (Set.mem_range_self w)
    omega
  · rename_i hn
    have hf : eigenMultiplicity G e z ≠ 2 := by
      rw [show n=0 by omega,Nat.cast_zero,Set.encard_eq_zero] at hc
      exact fun h => Set.notMem_empty z (hc ▸ (show z ∈ {x | eigenMultiplicity G e x = 2} from h))
    omega

theorem th_total {V : Type} [Fintype V] (G : SimpleGraph V) (e : ℝ)
    (s : Fin 4 → Set ℝ) (hd : ∀ i j, i ≠ j → Disjoint (s i) (s j))
    (hm : ∀ x, ((∃ i, x ∈ s i) → eigenMultiplicity G e x = 2) ∧
        ((∀ i, x ∉ s i) → eigenMultiplicity G e x ≤ 1)) :
    {x | eigenMultiplicity G e x = 2}.encard =
      (s 0).encard + (s 1).encard + (s 2).encard + (s 3).encard := by
  have H : {x | eigenMultiplicity G e x = 2} = {x | ∃ i, x ∈ s i} := by
    ext x
    refine ⟨fun h => ?_,(hm x).1⟩
    change eigenMultiplicity G e x = 2 at h
    change ∃ i, x ∈ s i
    by_contra! h'
    have := (hm x).2 h'
    omega
  rw [H,th_union_card s hd]

theorem wishpool_solution : wishpool_target_prop := by
  intro a b c ha hb hc mix d G
  have hmet : metricDimension G = 2 := th_metric ha hb hc
  refine ⟨th_odd mix,hmet,?_⟩
  intro e he lists N
  have hd : ∀ i j, i ≠ j → Disjoint (lists i) (lists j) := th_disj ha hb hc he
  have hm : ∀ x, ((∃ i, x ∈ lists i) → eigenMultiplicity G e x = 2) ∧
      ((∀ i, x ∉ lists i) → eigenMultiplicity G e x ≤ 1) :=
    fun _ => ⟨th_list_double ha hb hc mix he,th_simple ha hb hc mix he⟩
  have hp : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (by omega : 0 < a))
  have c0 : (lists 0).encard = ↑((d-1)/2) := th_common_card hp he
  have c1 : (lists 1).encard = ↑(pairCount a b c e) := th_pair_card (by omega : 0 < a) he
  have c2 : (lists 2).encard = ↑(pairCount a c b e) := th_pair_card (by omega : 0 < a) he
  have c3 : (lists 3).encard = ↑(pairCount b c a e) := th_pair_card (by omega : 0 < b) he
  have total : {x | eigenMultiplicity G e x = 2}.encard = ↑N := by
    rw [th_total G e lists hd hm,c0,c1,c2,c3]
    simp only [N,Nat.cast_add]
  have maxeq := th_max G e N total (by
    intro x
    by_cases h : ∃ i, x ∈ lists i
    · exact ((hm x).1 h).le
    · exact ((hm x).2 (not_exists.mp h)).trans (by decide))
  refine ⟨hd,hm,c0,c1,c2,c3,total,maxeq,?_⟩
  rw [maxeq,hmet]
  split <;> omega
