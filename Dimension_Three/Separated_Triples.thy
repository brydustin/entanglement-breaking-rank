theory Separated_Triples
  imports Equal_Functionals
begin

section \<open>Systems that are not rigid\<close>

text \<open>A reducible channel that is not rigid at $x$ has an orthonormal basis $x,u,v$ of pairwise separated vectors.\<close>

lemma plane_eigenbasis:
  fixes n :: "complex ^ 3" and U :: "complex ^ 3 ^ 3"
  assumes n: "n \<noteq> 0" and U: "\<And>v. cinner n v = 0 \<Longrightarrow> cinner n (U *v v) = 0"
    and iso: "\<And>v w. cinner n v = 0 \<Longrightarrow> cinner n w = 0 \<Longrightarrow> cinner (U *v v) (U *v w) = cinner v w"
  shows "\<exists>p q l k. cinner p p = 1 \<and> cinner q q = 1 \<and> cinner p q = 0 \<and> (\<forall>v. cinner n v = 0 \<longrightarrow> v = cinner p v *s p + cinner q v *s q) \<and>
    U *v p = l *s p \<and> U *v q = k *s q"
proof -
  obtain e1 where e1: "cinner e1 e1 = 1" "cinner n e1 = 0" using unit_in_plane[OF n] by blast
  obtain e2 where e2: "cinner e2 e2 = 1" "cinner n e2 = 0" "cinner e1 e2 = 0" "\<And>v. cinner n v = 0 \<Longrightarrow> v = cinner e1 v *s e1 + cinner e2 v *s e2"
    using plane_basis[OF n e1] by blast
  have e21: "cinner e2 e1 = 0" by (rule cinner_zero_flip[OF e2(3)])
  obtain l s t where lst: "s \<noteq> 0 \<or> t \<noteq> 0" "cinner e1 (U *v e1) * s + cinner e1 (U *v e2) * t = l * s" "cinner e2 (U *v e1) * s + cinner e2 (U *v e2) * t = l * t"
    using two_by_two_eigenvector[of "cinner e1 (U *v e1)" "cinner e1 (U *v e2)" "cinner e2 (U *v e1)" "cinner e2 (U *v e2)"] by blast
  let ?v = "s *s e1 + t *s e2"
  have v0: "?v \<noteq> 0"
  proof
    assume z: "?v = 0"
    have "s = cinner e1 ?v" "t = cinner e2 ?v" by (simp_all only: cinner_plus cinner_scale_right e1 e2 e21 mult_1_right mult_zero_right add_0_left add_0_right)
    thus False using lst(1) unfolding z by simp
  qed
  have nv: "cinner n ?v = 0" by (simp add: cinner_plus cinner_scale_right e1 e2)
  have Uv: "U *v ?v = l *s ?v"
  proof -
    let ?w = "U *v ?v"
    have "cinner e1 ?w = l * s" "cinner e2 ?w = l * t" using lst(2,3) by (simp_all add: matrix_vector_linear cinner_plus cinner_scale_right mult.commute)
    hence "?w = (l * s) *s e1 + (l * t) *s e2" using e2(4)[OF U[OF nv]] by simp
    thus ?thesis by (simp add: vec.scale_right_distrib vec.scale_scale)
  qed
  obtain r :: real where r: "r \<noteq> 0" "cinner (r *\<^sub>R ?v) (r *\<^sub>R ?v) = 1" using unit_multiple[OF v0] by blast
  define p where "p = of_real r *s ?v"
  have pp: "cinner p p = 1" using r(2) unfolding p_def by (simp only: vec_scaleR)
  have np: "cinner n p = 0" unfolding p_def cinner_scale_right nv by simp
  have Up: "U *v p = l *s p" unfolding p_def matrix_vector_linear(5) Uv vec.scale_scale by (simp only: mult.commute)
  obtain q where q: "cinner q q = 1" "cinner n q = 0" "cinner p q = 0" "\<And>v. cinner n v = 0 \<Longrightarrow> v = cinner p v *s p + cinner q v *s q"
    using plane_basis[OF n pp np] by blast
  have l0: "l \<noteq> 0" using iso[OF np np] unfolding Up cinner_scale_left pp by auto
  have "cnj l * cinner p (U *v q) = 0" using iso[OF np q(2)] unfolding Up cinner_scale_left q(3) .
  hence "U *v q = cinner q (U *v q) *s q" using q(4)[OF U[OF q(2)]] l0 by simp
  thus ?thesis using pp q Up by blast
qed

lemma unit_separated:
  assumes s: "separated A u v" and n: "u \<noteq> 0" "v \<noteq> 0" and o: "cinner x u = 0" "cinner x v = 0"
  shows "\<exists>u v. cinner u u = 1 \<and> cinner v v = 1 \<and> cinner x u = 0 \<and> cinner x v = 0 \<and> separated A u v"
proof -
  obtain k l :: real where k: "k \<noteq> 0" "cinner (k *\<^sub>R u) (k *\<^sub>R u) = 1" and l: "l \<noteq> 0" "cinner (l *\<^sub>R v) (l *\<^sub>R v) = 1" using unit_multiple n by metis
  have "cinner (of_real k *s u) (of_real k *s u) = 1" "cinner (of_real l *s v) (of_real l *s v) = 1" using k(2) l(2) by (simp_all only: vec_scaleR)
  moreover have "separated A (of_real k *s u) (of_real l *s v)" using s k(1) l(1) by (simp add: separated_scale)
  moreover have "cinner x (of_real k *s u) = 0" "cinner x (of_real l *s v) = 0" unfolding cinner_scale_right o by simp_all
  ultimately show ?thesis by blast
qed

lemma not_rigid:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes s: "splits A x" and r: "\<not> rigid A x"
  shows "\<exists>u v. cinner u u = 1 \<and> cinner v v = 1 \<and> cinner x u = 0 \<and> cinner x v = 0 \<and> separated A u v"
proof -
  note ch = splitsD(1)[OF s] and xx = splitsD(2)[OF s] and x0 = splitsD(4)[OF s]
  let ?S = "{W \<in> complement A 1. W *v x = 0 \<and> adj W *v x = 0}"
  have adj0: "adj 0 = (0 :: complex ^ 3 ^ 3)" by (simp add: adj_def vec_eq_iff)
  have S: "mspace.subspace ?S"
  proof (rule mspace.subspaceI)
    show "0 \<in> ?S" using mspace.subspace_0[OF subspace_perp] by (simp add: adj0 del: power_system.simps)
    show "X + Y \<in> ?S" if "X \<in> ?S" "Y \<in> ?S" for X Y
      using that mspace.subspace_add[OF subspace_perp, of X _ Y] by (simp add: matrix_vector_linear adj_add del: power_system.simps)
    show "mscale c X \<in> ?S" if "X \<in> ?S" for c X
      using that mspace.subspace_scale[OF subspace_perp, of X _ c] by (simp add: matrix_vector_linear mult_mscale del: power_system.simps)
  qed
  have Sa: "adj X \<in> ?S" if "X \<in> ?S" for X using that perp_power_system_adj by auto
  obtain R where "R \<in> ?S" "R \<noteq> 0" using r unfolding rigid_def by blast
  hence "\<not> ?S \<subseteq> {0}" by blast
  from hermitian_element[OF S Sa mspace.subspace_single_0 this] obtain H where H: "H \<in> complement A 1" "H *v x = 0" "adj H = H" "H \<noteq> 0" by blast
  obtain a b k where k: "k \<noteq> 0" and ab: "cinner a a = 1" "cinner b b = 1" "cinner a b = 0" and Hab: "H = mscale k (outer a a - outer b b)"
    using difference_of_projections[OF H(4,3) complement_traceless[OF ch H(1)] x0 H(2)] by blast
  have ba: "cinner b a = 0" by (rule cinner_zero_flip[OF ab(3)])
  have "mscale (1 / k) H \<in> complement A 1" by (rule mspace.subspace_scale[OF subspace_perp H(1)])
  hence D: "outer a a - outer b b \<in> complement A 1" using k unfolding Hab by (simp add: mspace.scale_scale)
  have "outer a a - outer b b = mscale (1 / k) H" unfolding Hab using k by (simp add: mspace.scale_scale)
  hence "(outer a a - outer b b) *v x = 0" using H(2) by (simp add: matrix_vector_linear(2))
  hence z: "cinner a x *s a - cinner b x *s b = 0" by (simp only: matrix_vector_linear(3) cinner_outer)
  have "cinner a (cinner a x *s a - cinner b x *s b) = cinner a x" "cinner b (cinner a x *s a - cinner b x *s b) = - cinner b x"
    by (simp_all add: cinner_diff cinner_scale_right ab ba)
  hence o: "cinner x a = 0" "cinner x b = 0" unfolding z using cinner_zero_flip[of a x] cinner_zero_flip[of b x] by simp_all
  have a0: "a \<noteq> 0" and b0: "b \<noteq> 0" using ab by auto
  have gr: "cinner (N *v b) (M *v b) = cinner (N *v a) (M *v a)" if "M \<in> kraus_space A" "N \<in> kraus_space A" for M N
  proof -
    have "trace (M ** (outer a a - outer b b) ** adj N) = 0" using D that unfolding first_complement by blast
    thus ?thesis by (simp add: trace_outer_diff)
  qed
  show ?thesis
  proof (cases "\<exists>a'. pure_image A a a'")
    case True
    then obtain a' where p: "pure_image A a a'" by blast
    obtain w where w: "\<And>M. M \<in> kraus_space A \<Longrightarrow> M *v b = cinner a' (M *v a) *s w"
      using isometry_linear_part[OF p ch, of b] gr by metis
    note im = pure_imageD(3)[OF p kraus_in_space]
    have "(\<Sum>i\<in>UNIV. cnj (cinner a' (A i *v a)) * cinner a' (A i *v a)) = cinner a a" unfolding channel_columns[OF ch, of a a, symmetric]
      by (intro sum.cong refl, subst (3) im, subst (3) im) (simp add: cinner_scale_left cinner_scale_right pure_imageD(2)[OF p])
    moreover have "(\<Sum>i\<in>UNIV. cnj (cinner a' (A i *v a)) * cinner a' (A i *v a)) * cinner a' w = cinner a b"
      unfolding channel_columns[OF ch, of a b, symmetric] sum_distrib_right
      by (intro sum.cong refl, subst (3) im, subst w[OF kraus_in_space]) (simp add: cinner_scale_left cinner_scale_right)
    ultimately have "cinner a' w = 0" using ab by simp
    hence "cinner (M *v a) (N *v b) = 0" if "M \<in> kraus_space A" "N \<in> kraus_space A" for M N
      by (subst pure_imageD(3)[OF p that(1)], subst w[OF that(2)]) (simp add: cinner_scale_left cinner_scale_right)
    hence "separated A a b" unfolding separated_def by blast
    thus ?thesis using ab o by blast
  next
    case False
    obtain M1 M2 where M12: "M1 \<in> kraus_space A" "M2 \<in> kraus_space A" "M1 *v a \<noteq> 0" "\<And>c. M2 *v a \<noteq> c *s (M1 *v a)" using line_or_two[OF ch a0] False by blast
    obtain T where T: "T \<in> kraus_space A" "T *v x \<noteq> 0" using no_common_kernel[OF ch, of x] x0 by blast
    let ?n = "T *v x"
    have n: "cinner ?n (M *v a) = 0" "cinner ?n (M *v b) = 0" if "M \<in> kraus_space A" for M
      by (rule separatedD[OF splitsD(3)[OF s o(1)] T(1) that], rule separatedD[OF splitsD(3)[OF s o(2)] T(1) that])
    have L: "\<exists>M\<in>kraus_space A. v = M *v a" if v: "cinner ?n v = 0" for v
    proof -
      obtain c d where "v = c *s (M1 *v a) + d *s (M2 *v a)" using spanned_by_two[OF T(2) n(1)[OF M12(1)] n(1)[OF M12(2)] v M12(3,4)] by blast
      hence "v = (mscale c M1 + mscale d M2) *v a" by (simp add: matrix_vector_linear)
      thus ?thesis using M12(1,2) by (intro bexI[of _ "mscale c M1 + mscale d M2"]) (simp_all add: kraus_space_add kraus_space_scale)
    qed
    obtain U :: "complex ^ 3 ^ 3" where U: "\<And>i. U *v (A i *v a) = A i *v b"
      using equal_gram_matrices[of "\<lambda>i. A i *v b" "\<lambda>i. A i *v a", OF gr[OF kraus_in_space kraus_in_space]] by blast
    have U': "U *v (M *v a) = M *v b" if "M \<in> kraus_space A" for M
      using that by (induction rule: kraus_space_induct) (simp_all add: matrix_vector_linear U)
    have "\<exists>p q l k. cinner p p = 1 \<and> cinner q q = 1 \<and> cinner p q = 0 \<and> (\<forall>v. cinner ?n v = 0 \<longrightarrow> v = cinner p v *s p + cinner q v *s q) \<and> U *v p = l *s p \<and> U *v q = k *s q"
    proof (rule plane_eigenbasis[OF T(2)])
      fix v assume "cinner ?n v = 0"
      from L[OF this] show "cinner ?n (U *v v) = 0" using U' n(2) by auto
    next
      fix v w assume "cinner ?n v = 0" "cinner ?n w = 0"
      then obtain M N where "M \<in> kraus_space A" "v = M *v a" "N \<in> kraus_space A" "w = N *v a" using L by metis
      thus "cinner (U *v v) (U *v w) = cinner v w" using U' gr by simp
    qed
    then obtain p q l k where pq: "cinner p p = 1" "cinner q q = 1" "cinner p q = 0" and e: "\<And>v. cinner ?n v = 0 \<Longrightarrow> v = cinner p v *s p + cinner q v *s q"
      and Up: "U *v p = l *s p" and Uq: "U *v q = k *s q" by blast
    have images: "M *v (b - k *s a) = ((l - k) * cinner p (M *v a)) *s p" "M *v (b - l *s a) = ((k - l) * cinner q (M *v a)) *s q" if M: "M \<in> kraus_space A" for M
    proof -
      let ?c = "cinner p (M *v a)" and ?d = "cinner q (M *v a)"
      have e': "M *v a = ?c *s p + ?d *s q" by (rule e[OF n(1)[OF M]])
      have "M *v b = U *v (?c *s p + ?d *s q)" using U'[OF M] e' by simp
      hence f: "M *v b = (?c * l) *s p + (?d * k) *s q" by (simp add: matrix_vector_linear Up Uq vec.scale_scale)
      have "M *v (b - k *s a) = (?c * l) *s p + (?d * k) *s q - k *s (?c *s p + ?d *s q)" unfolding matrix_vector_linear f using e' by simp
      thus "M *v (b - k *s a) = ((l - k) * ?c) *s p" by (simp add: vec_eq_iff algebra_simps)
      have "M *v (b - l *s a) = (?c * l) *s p + (?d * k) *s q - l *s (?c *s p + ?d *s q)" unfolding matrix_vector_linear f using e' by simp
      thus "M *v (b - l *s a) = ((k - l) * ?d) *s q" by (simp add: vec_eq_iff algebra_simps)
    qed
    have sep: "separated A (b - k *s a) (b - l *s a)" unfolding separated_def by (simp add: images cinner_scale_left cinner_scale_right pq(3))
    have "b \<noteq> c *s a" for c by (rule orthogonal_nonparallel[OF ab(3) b0])
    hence "b - k *s a \<noteq> 0" "b - l *s a \<noteq> 0" by simp_all
    from unit_separated[OF sep this, of x] show ?thesis using o by (simp add: cinner_diff cinner_scale_right)
  qed
qed

lemma separated_triple_pure:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes ch: "channel A" and s: "separated A a b" "separated A a c" "separated A b c" and n: "a \<noteq> 0" "b \<noteq> 0" "c \<noteq> 0"
  shows "\<exists>a'. pure_image A a a'"
proof (rule ccontr)
  assume "\<not> ?thesis"
  then obtain M1 M2 where M: "M1 \<in> kraus_space A" "M2 \<in> kraus_space A" "M1 *v a \<noteq> 0" "\<And>c. M2 *v a \<noteq> c *s (M1 *v a)" using line_or_two[OF ch n(1)] by blast
  obtain w where w: "\<And>v. cinner (M1 *v a) v = 0 \<Longrightarrow> cinner (M2 *v a) v = 0 \<Longrightarrow> v = cinner w v *s w" using common_perp[OF M(3,4)] by blast
  obtain P where P: "P \<in> kraus_space A" "P *v b \<noteq> 0" using no_common_kernel[OF ch, of b] n(2) by blast
  obtain Q where Q: "Q \<in> kraus_space A" "Q *v c \<noteq> 0" using no_common_kernel[OF ch, of c] n(3) by blast
  have Pb: "P *v b = cinner w (P *v b) *s w" by (rule w; rule separatedD[OF s(1)]; rule M P)
  have Qc: "Q *v c = cinner w (Q *v c) *s w" by (rule w; rule separatedD[OF s(2)]; rule M Q)
  have "cinner (cinner w (P *v b) *s w) (cinner w (Q *v c) *s w) = 0" using separatedD[OF s(3) P(1) Q(1)] Pb Qc by simp
  hence "cnj (cinner w (P *v b)) * (cinner w (Q *v c) * cinner w w) = 0" by (simp only: cinner_scale_left cinner_scale_right mult_ac)
  hence "cinner w (P *v b) = 0 \<or> cinner w (Q *v c) = 0 \<or> w = 0" by (auto simp: cinner_self_zero)
  thus False using Pb Qc P(2) Q(2) by (metis vec.scale_zero_left vec.scale_zero_right)
qed

lemma power_step: "complement A k \<subseteq> complement A l \<Longrightarrow> complement A (Suc k) \<subseteq> complement A (Suc l)"
  unfolding perp_power_system_Suc[abs_def] subset_iff perp_power_system_Suc by blast

end
