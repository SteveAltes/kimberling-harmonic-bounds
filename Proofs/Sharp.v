(* Best constant shifts in c/(t+shift) for integer indices.
   Theorem sharp_integer_shifts formalizes Theorem 5 of the manuscript. *)
Require Export Refined.
Open Scope R_scope.

Definition adjust (n : nat) := c1 / (rest n - b0) - tt n.
Definition beta := 2789/3410.
Definition kappa := 791675/2441901.
Definition lowerA (t : R) := beta - kappa/(t-4).
Definition upperA (t : R) := beta - kappa/(t+7).
Definition test (t w d : R) := c1*d - (t+w)*(1-(6*t+b0)*d).

Lemma test_change (t w d e : R) (ht : 2 <= t) (hw : -2 < w) (h : d < e) :
    test t w d < test t w e.
Proof.
  assert (0 < (t+w)*(6*t+b0)).
  { unfold b0. apply Rmult_lt_0_compat; lra. }
  pose proof (Rmult_lt_compat_l _ _ _ H h) as K.
  unfold test,c1. nra.
Qed.
Lemma test_factor (n : nat) (hn : (1<=n)%nat) (w : R) :
  (adjust n-w)*((rest n-b0)*gap n) = test (tt n) w (gap n).
Proof.
  pose proof (proj1 (uniform _ hn)) as p. pose proof (gap_positive _ hn) as q.
  unfold adjust,test,rest in *. field. split; [lra|].
  assert (0 < (/gap n - 6*tt n - b0)*gap n) by (apply Rmult_lt_0_compat; lra).
  assert ((/gap n - 6*tt n - b0)*gap n = 1-6*tt n*gap n-b0*gap n)
    by (field; lra). lra.
Qed.
Lemma adjust_inside (n : nat) (hn : (1<=n)%nat) (l r : R)
    (hl : 0 < test (tt n) l (gap n)) (hr : test (tt n) r (gap n) < 0) :
    l < adjust n < r.
Proof.
  rewrite <- (test_factor _ hn l) in hl. rewrite <- (test_factor _ hn r) in hr.
  assert (h : 0 < (rest n-b0)*gap n).
  { apply Rmult_lt_0_compat; [pose proof (uniform _ hn); lra|apply gap_positive; exact hn]. }
  split; apply (Rmult_lt_reg_r _ _ _ h); nra.
Qed.

Lemma certificate_left (t : R) (ht : 30 <= t) : 0 < test t (lowerA t) (lo6 t).
Proof.
  assert (h : test t (lowerA t) (lo6 t) =
    (586114045*t^3+11986539039*t^2+5800312494*t+542106730)/
    (22563165240*t^6*(t-4))).
  { unfold test,lowerA,lo6,beta,kappa,b0,c1. field. split; lra. }
  rewrite h. apply Rdiv_lt_0_compat.
  - pose proof (pow_le t 3 (ltac:(lra))). nra.
  - apply Rmult_lt_0_compat; [|lra].
    apply Rmult_lt_0_compat; [lra|apply pow_lt; lra].
Qed.
Lemma certificate_right (t : R) (ht : 30 <= t) : test t (upperA t) (hi6 t) < 0.
Proof.
  assert (h : - test t (upperA t) (hi6 t) =
    (11952353523*(t-30)^3+836778509826*(t-30)^2+
      17710072415508*(t-30)+100848323819576)/(97773716040*t^6*(t+7))).
  { unfold test,upperA,hi6,beta,kappa,b0,c1. field. split; lra. }
  assert (p : 0 < - test t (upperA t) (hi6 t)).
  { rewrite h. apply Rdiv_lt_0_compat.
    - pose proof (pow_le (t-30) 3 (ltac:(lra))).
      pose proof (pow_le (t-30) 2 (ltac:(lra))). lra.
    - apply Rmult_lt_0_compat; [|lra].
      apply Rmult_lt_0_compat; [lra|apply pow_lt; lra]. }
  lra.
Qed.

Lemma tt_thirty (n : nat) (hn : (5<=n)%nat) : 30 <= tt n.
Proof.
  pose proof (le_INR _ _ hn) as p. cbn [INR] in p. rewrite tt_eq. nra.
Qed.
Lemma adjust_tail (n : nat) (hn : (5<=n)%nat) :
    lowerA (tt n) < adjust n < upperA (tt n).
Proof.
  pose proof (tt_thirty _ hn) as ht.
  assert (hp : (1<=n)%nat) by lia.
  destruct (refined_gap _ hp) as [l r].
  apply (adjust_inside _ hp).
  - refine (Rlt_trans _ _ _ (certificate_left _ ht) _).
    apply test_change; [lra| |exact l].
    unfold lowerA,beta,kappa.
    pose proof (proj1 (Rdiv_lt_1 (791675/2441901) (tt n-4)
      (ltac:(lra))) (ltac:(lra))). lra.
  - refine (Rlt_trans _ _ _ _ (certificate_right _ ht)).
    apply test_change; [lra| |exact r].
    unfold upperA,beta,kappa.
    pose proof (proj1 (Rdiv_lt_1 (791675/2441901) (tt n+7)
      (ltac:(lra))) (ltac:(lra))). lra.
Qed.
Lemma adjust_tail_step (n : nat) (hn : (5<=n)%nat) : adjust n < adjust (S n).
Proof.
  pose proof (tt_thirty _ hn) as ht.
  assert (hk : tt n + 7 < tt (S n) - 4).
  { pose proof (le_INR _ _ hn) as p. cbn [INR] in p.
    rewrite !tt_eq,S_INR. nra. }
  refine (Rlt_trans _ _ _ (proj2 (adjust_tail _ hn)) _).
  refine (Rlt_trans _ _ _ _ (proj1 (adjust_tail (S n) (ltac:(lia))))).
  unfold lowerA,upperA,Rdiv. apply Rplus_lt_compat_l. apply Ropp_lt_contravar.
  apply Rmult_lt_compat_l; [unfold kappa; lra|].
  apply Rinv_lt_contravar; [apply Rmult_lt_0_compat; lra|exact hk].
Qed.

(* The first five indices all use the same rational enclosure at n = 5. *)
Lemma at_five :
  319638377/57736800000 < gap 5 < 363588660307/65675610000000.
Proof.
  pose proof (refined_gap 5 (ltac:(lia))) as h.
  replace (tt 5) with 30 in h by (rewrite tt_eq; cbn [INR]; ring).
  unfold lo6,hi6 in h. lra.
Qed.
Lemma gap5val : gap 5 = euler - 1331492839973/2329089562800.
Proof. unfold gap,nt. cbn [har Nat.mul Nat.add INR]. field. Qed.

Ltac first_test n k :=
  let h := fresh "h" in let g := fresh "g" in
  pose proof at_five as h; rewrite gap5val in h;
  assert (g : gap n = euler - k) by (unfold gap,nt; cbn [har Nat.mul Nat.add INR]; field);
  apply (adjust_inside n (ltac:(lia)));
  rewrite g,tt_eq; cbn [INR]; unfold test,c1,b0; lra.

Lemma aone : 7778/10000 < adjust 1 < 7779/10000.
Proof. first_test 1%nat (1/2). Qed.
Lemma atwo : 787/1000 < adjust 2 < 788/1000.
Proof. first_test 2%nat (11/20). Qed.
Lemma athree : 798/1000 < adjust 3 < 799/1000.
Proof. first_test 3%nat (15619/27720). Qed.
Lemma afour : 804/1000 < adjust 4 < 805/1000.
Proof. first_test 4%nat (2943155/5173168). Qed.
Lemma afive : 805/1000 < adjust 5 < 809/1000.
Proof.
  pose proof at_five. apply (adjust_inside 5 (ltac:(lia)));
  rewrite tt_eq; cbn [INR]; unfold test,c1,b0; lra.
Qed.

Theorem adjust_strict (n : nat) (hn : (1<=n)%nat) : adjust n < adjust (S n).
Proof.
  destruct (le_dec 5 n) as [h|h]; [exact (adjust_tail_step _ h)|].
  assert (n=1%nat \/ n=2%nat \/ n=3%nat \/ n=4%nat) by lia.
  pose proof aone. pose proof atwo. pose proof athree. pose proof afour. pose proof afive.
  destruct H as [h1 | [h1 | [h1 | h1]]]; subst n; lra.
Qed.

Lemma third_ends (a : R) (ha : -4 <= a) :
    is_lim_seq (fun n => beta - kappa/(tt n+a)) beta.
Proof.
  assert (L : is_lim_seq (fun n => tt n + a) p_infty).
  { refine (is_lim_seq_le_p_loc INR _ _ is_lim_seq_INR).
    exists 5%nat. intros n hn.
    pose proof (le_INR _ _ hn) as H. cbn [INR] in H. rewrite tt_eq. nra. }
  pose proof (is_lim_seq_inv _ _ L (ltac:(discriminate))) as J.
  change (is_lim_seq (fun n => / (tt n+a)) 0) in J.
  pose proof (is_lim_seq_mult' _ _ _ _ (is_lim_seq_const kappa) J) as M.
  rewrite Rmult_0_r in M.
  pose proof (is_lim_seq_minus' _ _ _ _ (is_lim_seq_const beta) M) as K.
  rewrite Rminus_0_r in K. exact K.
Qed.
Theorem adjust_limit : is_lim_seq adjust beta.
Proof.
  refine (is_lim_seq_le_le_loc _ _ _ _ _ (third_ends (-4) (ltac:(lra)))
    (third_ends 7 (ltac:(lra)))).
  exists 5%nat. intros n hn. pose proof (adjust_tail _ hn) as h.
  replace (tt n + -4) with (tt n-4) by lra. unfold lowerA,upperA in h. lra.
Qed.

Lemma adjust_min (n : nat) (hn : (1<=n)%nat) : adjust 1 <= adjust n.
Proof.
  induction n as [|k ih]; [lia|]. destruct k as [|k]; [lra|].
  pose proof (adjust_strict (S k) (ltac:(lia))).
  specialize (ih (ltac:(lia))). lra.
Qed.
Lemma adjust_max (n : nat) (hn : (1<=n)%nat) : adjust n < beta.
Proof.
  pose proof (proj1 (is_lim_seq_incr_1 _ _) adjust_limit) as L.
  assert (inc : forall k, adjust (S k) <= adjust (S (S k))).
  { intros k. pose proof (adjust_strict (S k) (ltac:(lia))). lra. }
  pose proof (is_lim_seq_incr_compare _ _ L inc n).
  pose proof (adjust_strict _ hn). lra.
Qed.

Definition curve (n : nat) (w : R) := b0 + c1/(tt n+w).
Lemma curve_factor (n : nat) (hn : (1<=n)%nat) (w : R) (hw : -2 < w) :
   (curve n w - rest n)*(tt n+w) = (adjust n-w)*(rest n-b0).
Proof.
  pose proof (proj1 (uniform _ hn)). pose proof (tt_ge _ hn).
  unfold curve,adjust. field. split; lra.
Qed.
Lemma curve_iff (n : nat) (hn : (1<=n)%nat) (w : R) (hw : -2 < w) :
    curve n w < rest n <-> adjust n < w.
Proof.
  pose proof (curve_factor n hn w hw) as H.
  pose proof (proj1 (uniform _ hn)) as hp. pose proof (tt_ge _ hn) as ht.
  assert (h1 : 0 < rest n-b0) by lra. assert (h2 : 0 < tt n+w) by lra.
  split; intro h.
  - apply (Rmult_lt_reg_r _ _ _ h1).
    pose proof (Rmult_lt_compat_r _ _ _ h2 h). nra.
  - apply (Rmult_lt_reg_r _ _ _ h2).
    pose proof (Rmult_lt_compat_r _ _ _ h1 h). nra.
Qed.
Lemma upper_iff (n : nat) (hn : (1<=n)%nat) (w : R) (hw : -2 < w) :
   rest n <= curve n w <-> w <= adjust n.
Proof.
  pose proof (curve_iff n hn w hw) as h.
  split; intro k; apply Rnot_lt_le; intro l;
    [apply (proj2 h) in l|apply (proj1 h) in l]; lra.
Qed.
Lemma best_lower (w : R) (hw : -2 < w) :
  (forall n, (1<=n)%nat -> curve n w < rest n) <-> beta <= w.
Proof.
  split.
  - intro h.
    refine (is_lim_seq_le_loc adjust (fun _ => w) beta w _ adjust_limit
      (is_lim_seq_const w)).
    exists 1%nat. intros n hn. apply Rlt_le. exact (proj1 (curve_iff _ hn _ hw) (h n hn)).
  - intros h n hn. apply (proj2 (curve_iff _ hn _ hw)).
    pose proof (adjust_max n hn). lra.
Qed.
Lemma best_upper (w : R) (hw : -2 < w) :
  (forall n, (1<=n)%nat -> rest n <= curve n w) <-> w <= adjust 1.
Proof.
  split.
  - intro h. apply (proj1 (upper_iff 1 (ltac:(lia)) _ hw)). apply h. lia.
  - intros h n hn. apply (proj2 (upper_iff _ hn _ hw)).
    pose proof (adjust_min n hn). lra.
Qed.

(* Only integer indices. The minimizing shift is not asserted for all real x. *)
Theorem sharp_integer_shifts :
  (forall n, (1<=n)%nat ->
      adjust n < adjust (S n) /\
      adjust 1 <= adjust n < beta /\
      curve n beta < rest n <= curve n (adjust 1)) /\
  is_lim_seq adjust beta /\
  rest 1 = curve 1 (adjust 1) /\
  (forall w : R, -2 < w ->
    ((forall n, (1<=n)%nat -> curve n w < rest n) <-> beta <= w) /\
    ((forall n, (1<=n)%nat -> rest n <= curve n w) <-> w <= adjust 1)).
Proof.
  assert (p : -2 < adjust 1) by (pose proof aone; lra).
  assert (q : -2 < beta) by (unfold beta; lra).
  split.
  - intros n hn. split; [exact (adjust_strict n hn)|].
    split; [exact (conj (adjust_min _ hn) (adjust_max _ hn))|].
    split; [apply (proj2 (curve_iff _ hn _ q)); exact (adjust_max _ hn)|
            apply (proj2 (upper_iff _ hn _ p)); exact (adjust_min _ hn)].
  - split; [exact adjust_limit|]. split.
    + pose proof (curve_factor 1 (ltac:(lia)) _ p) as h.
      pose proof (tt_ge 1 (ltac:(lia))).
      assert (g : (curve 1 (adjust 1) - rest 1)*(tt 1+adjust 1) = 0) by nra.
      destruct (Rmult_integral _ _ g); lra.
    + intros w hw. exact (conj (best_lower _ hw) (best_upper _ hw)).
Qed.
Print Assumptions sharp_integer_shifts.
