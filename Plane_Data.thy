theory Plane_Data
  imports Triple_Identities Plane_Families
begin

section \<open>Symmetric data of a plane family in dimension four\<close>

text \<open>The numbers $e_{jk}$, $s_{jk}$ and the vectors $n_{jk}$ can be chosen such that
$e_{kj}=\overline{e_{jk}}$, $s_{kj}=s_{jk}$ and $n_{kj}=n_{jk}$.\<close>

definition plane_data ::
    "('k \<Rightarrow> complex ^ 2 ^ 'd::finite) \<Rightarrow> ('k \<Rightarrow> 'k \<Rightarrow> complex) \<Rightarrow> ('k \<Rightarrow> 'k \<Rightarrow> real) \<Rightarrow> ('k \<Rightarrow> 'k \<Rightarrow> real ^ 3) \<Rightarrow> bool" where
  "plane_data V e s n \<longleftrightarrow> (\<forall>j k. j \<noteq> k \<longrightarrow>
     cmod (e j k) = 1 \<and> e k j = cnj (e j k) \<and> s k j = s j k \<and> n k j = n j k \<and>
     n j k \<bullet> n j k = 1 / 3 + (s j k)\<^sup>2 / 9 \<and>
     (\<forall>\<alpha> \<beta>. (adj (V j) ** V k) $ \<alpha> $ \<beta> = e j k * pauli_mat (s j k) (n j k) $ \<alpha> $ \<beta>))"

lemma pauli_form_cnj: "cnj (pauli_form s a b c $ \<beta> $ \<alpha>) = pauli_form s a b c $ \<alpha> $ \<beta>"
  using exhaust_2[of \<alpha>] exhaust_2[of \<beta>] by (elim disjE) (simp_all add: complex_eq_iff)

lemma pauli_mat_cnj: "cnj (pauli_mat s n $ \<beta> $ \<alpha>) = pauli_mat s n $ \<alpha> $ \<beta>"
  unfolding pauli_mat_def by (rule pauli_form_cnj)

lemma adj_pauli_mat: "adj (pauli_mat s n) = pauli_mat s n"
  by (simp add: adj_def vec_eq_iff pauli_mat_cnj)

lemma plane_dataD:
  assumes "plane_data V e s n" and "j \<noteq> k"
  shows "cmod (e j k) = 1" "e k j = cnj (e j k)" "s k j = s j k" "n k j = n j k"
    and "n j k \<bullet> n j k = 1 / 3 + (s j k)\<^sup>2 / 9"
    and "(adj (V j) ** V k) $ \<alpha> $ \<beta> = e j k * pauli_mat (s j k) (n j k) $ \<alpha> $ \<beta>"
  using assms unfolding plane_data_def by blast+

definition trace_condition :: "real \<Rightarrow> ('k \<Rightarrow> 'k \<Rightarrow> real) \<Rightarrow> ('k \<Rightarrow> 'k \<Rightarrow> real ^ 3) \<Rightarrow> bool" where
  "trace_condition t s n \<longleftrightarrow> (\<forall>j k. j \<noteq> k \<longrightarrow> (s j k / 3 + n j k $ 3) *
     (s j k / 3 + 2 * nu 4 t * sqrt (1 - (nu 4 t)\<^sup>2) * n j k $ 1 + (2 * (nu 4 t)\<^sup>2 - 1) * n j k $ 3) = tau 4 t)"

theorem plane_data_exists:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes F: "plane_family t V" and d: "CARD('d) = 4"
  shows "\<exists>e s n. plane_data V e s n \<and> trace_condition t s n"
proof -
  let ?Q = "\<lambda>j k e s (v :: real ^ 3). cmod e = 1 \<and> v \<bullet> v = 1 / 3 + s\<^sup>2 / 9 \<and>
     (\<forall>\<alpha> \<beta>. (adj (V j) ** V k) $ \<alpha> $ \<beta> = e * pauli_mat s v $ \<alpha> $ \<beta>) \<and>
     (s / 3 + v $ 3) * (s / 3 + 2 * nu 4 t * sqrt (1 - (nu 4 t)\<^sup>2) * v $ 1 + (2 * (nu 4 t)\<^sup>2 - 1) * v $ 3) = tau 4 t"
  have "\<exists>e s v. ?Q j k e s v" if "j \<noteq> k" for j k
  proof -
    from F that obtain e s a b c where 1: "cmod e = 1" and 2: "a\<^sup>2 + b\<^sup>2 + c\<^sup>2 = 1 / (real CARD('d) - 1) + s\<^sup>2"
      and 3: "\<forall>\<alpha> \<beta>. (adj (V j) ** V k) $ \<alpha> $ \<beta> = e * pauli_form s a b c $ \<alpha> $ \<beta>"
      and 4: "(s + c) * (s + 2 * nu CARD('d) t * sqrt (1 - (nu CARD('d) t)\<^sup>2) * a + (2 * (nu CARD('d) t)\<^sup>2 - 1) * c) = tau CARD('d) t"
      unfolding plane_family_def by blast
    have "?Q j k e (3 * s) (vector [a, b, c])"
      using 1 2 3 4 d by (simp add: pauli_mat_def inner_vec_def sum_3 power2_eq_square)
    thus ?thesis by blast
  qed
  hence "\<forall>j k. \<exists>e s v. j \<noteq> k \<longrightarrow> ?Q j k e s v" by blast
  then obtain e s v where Q: "\<And>j k. j \<noteq> k \<Longrightarrow> ?Q j k (e j k) (s j k) (v j k)" by metis
  obtain f :: "'k \<Rightarrow> nat" where f: "inj f" using finite_imp_inj_to_nat_seg[of "UNIV :: 'k set"] by auto
  define e' s' v' where "e' j k = (if f j < f k then e j k else cnj (e k j))"
    and "s' j k = (if f j < f k then s j k else s k j)" and "v' j k = (if f j < f k then v j k else v k j)" for j k
  have lt: "f j < f k \<or> f k < f j" if "j \<noteq> k" for j k using f that by (metis injD linorder_neqE_nat)
  have sym: "(adj (V k) ** V j) $ \<alpha> $ \<beta> = cnj ((adj (V j) ** V k) $ \<beta> $ \<alpha>)" for j k \<alpha> \<beta>
  proof -
    have "adj (V k) ** V j = adj (adj (V j) ** V k)" by (simp add: adj_mult)
    thus ?thesis by (simp add: adj_def)
  qed
  have R: "?Q j k (e' j k) (s' j k) (v' j k) \<and> e' k j = cnj (e' j k) \<and> s' k j = s' j k \<and> v' k j = v' j k" if jk: "j \<noteq> k" for j k
  proof (cases "f j < f k")
    case True
    thus ?thesis using Q[OF jk] by (simp add: e'_def s'_def v'_def)
  next
    case False
    hence kj: "f k < f j" using lt[OF jk] by blast
    have "(adj (V j) ** V k) $ \<alpha> $ \<beta> = cnj (e k j) * pauli_mat (s k j) (v k j) $ \<alpha> $ \<beta>" for \<alpha> \<beta>
      unfolding sym[of j k] using Q[OF jk[symmetric]] by (simp add: pauli_mat_cnj)
    thus ?thesis using Q[OF jk[symmetric]] kj False by (simp add: e'_def s'_def v'_def)
  qed
  hence "plane_data V e' s' v'" "trace_condition t s' v'"
    unfolding plane_data_def trace_condition_def by blast+
  thus ?thesis by blast
qed

subsection \<open>The identities of Section 3.2 for three planes\<close>

lemma scaled_mult_left: "(\<chi> i j. c * (A :: complex ^ 'n ^ 'm) $ i $ j) ** B = (\<chi> i j. c * (A ** B) $ i $ j)"
  by (simp add: matrix_matrix_mult_def vec_eq_iff sum_distrib_left mult_ac)

lemma scaled_mult_right: "B ** (\<chi> i j. c * (A :: complex ^ 'n ^ 'm::finite) $ i $ j) = (\<chi> i j. c * (B ** A) $ i $ j)"
  by (simp add: matrix_matrix_mult_def vec_eq_iff sum_distrib_left mult_ac)

lemma triple_matrix_identity:
  fixes V :: "'k \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes D: "plane_data V e s n" and iso: "\<And>k. adj (V k) ** V k = mat 1" and d: "CARD('d) = 4"
    and ij: "i \<noteq> j" and jk: "j \<noteq> k" and ki: "k \<noteq> i"
  defines "\<psi> \<equiv> e i j * e j k * e k i"
    and "P \<equiv> pauli_form (2 / 3 - 2 * (s i j / 3)\<^sup>2) (2 * (s i j / 3) * n i j $ 1) (2 * (s i j / 3) * n i j $ 2) (2 * (s i j / 3) * n i j $ 3)"
    and "Q \<equiv> pauli_form (- 4 / 3 * (s i j / 3)) (- 2 / 3 * n i j $ 1) (- 2 / 3 * n i j $ 2) (- 2 / 3 * n i j $ 3)"
    and "Z1 \<equiv> pauli_mat (s j k) (n j k)" and "Z2 \<equiv> pauli_mat (s k i) (n k i)"
  shows "(Z2 ** P ** Z2 + Z1 ** P ** Z1) $ \<alpha> $ \<beta> + cnj \<psi> * (Z1 ** Q ** Z2) $ \<alpha> $ \<beta> + \<psi> * (Z2 ** Q ** Z1) $ \<alpha> $ \<beta>
      = mat (complex_of_real (4 / 9 - 4 * (s i j / 3)\<^sup>2)) $ \<alpha> $ \<beta>"
proof -
  note ij' = plane_dataD[OF D ij] and jk' = plane_dataD[OF D jk] and ki' = plane_dataD[OF D ki]
  have u: "e i j * cnj (e i j) = 1" "e j k * cnj (e j k) = 1" "e k i * cnj (e k i) = 1"
    using ij'(1) jk'(1) ki'(1) by (simp_all only: complex_norm_square[symmetric]) simp_all
  define Z3 where "Z3 = pauli_mat (s i j) (n i j)"
  define V2 where "V2 = (\<chi> a b. cnj (e i j) * V j $ a $ b)"
  define V3 where "V3 = (\<chi> a b. e k i * V k $ a $ b)"
  have m: "adj (V i) ** V j = (\<chi> a b. e i j * Z3 $ a $ b)" "adj (V j) ** V k = (\<chi> a b. e j k * Z1 $ a $ b)"
    "adj (V k) ** V i = (\<chi> a b. e k i * Z2 $ a $ b)"
    using ij'(6) jk'(6) ki'(6) by (simp_all add: vec_eq_iff Z3_def Z1_def Z2_def)
  have adjs: "adj (\<chi> a b. c * A $ a $ b) = (\<chi> a b. cnj c * adj A $ a $ b)" for c and A :: "complex ^ 'x ^ 'y"
    by (simp add: adj_def vec_eq_iff)
  have mkj: "adj (V k) ** V j = (\<chi> a b. cnj (e j k) * Z1 $ a $ b)"
  proof -
    have "adj (V k) ** V j = adj (adj (V j) ** V k)" by (simp add: adj_mult)
    thus ?thesis unfolding m adjs by (simp add: Z1_def adj_pauli_mat)
  qed
  have v2: "adj V2 ** V2 = mat 1" and v3: "adj V3 ** V3 = mat 1"
    unfolding V2_def V3_def adjs scaled_mult_left scaled_mult_right iso using u(1,3)
    by (simp_all add: vec_eq_iff mat_def mult.assoc[symmetric] mult.commute[of "cnj _"])
  have z3: "adj (V i) ** V2 = Z3"
    unfolding V2_def scaled_mult_right m using u(1) by (simp add: vec_eq_iff mult.assoc[symmetric] mult.commute[of "cnj _"])
  have t1: "Z2 = adj V3 ** V i"
    unfolding V3_def adjs scaled_mult_left m using u(3) by (simp add: vec_eq_iff mult.assoc[symmetric] mult.commute[of "cnj _"])
  have t2: "(\<chi> a b. cnj \<psi> * Z1 $ a $ b) = adj V3 ** V2"
    unfolding V3_def V2_def adjs scaled_mult_left scaled_mult_right mkj by (simp add: vec_eq_iff \<psi>_def mult_ac)
  have nn: "(n i j $ 1)\<^sup>2 + (n i j $ 2)\<^sup>2 + (n i j $ 3)\<^sup>2 = 1 / 3 + (s i j / 3)\<^sup>2"
    using ij'(5) by (simp add: inner_vec_def sum_3 power2_eq_square)
  note PQ = pauli_pair_inverse[OF nn, folded P_def Q_def pauli_mat_def Z3_def]
  have hP: "adj P = P" "adj Q = Q" by (simp_all add: P_def Q_def adj_def vec_eq_iff pauli_form_cnj)
  have hZ: "adj Z3 = Z3" "adj Z1 = Z1" "adj Z2 = Z2" by (simp_all add: Z1_def Z2_def Z3_def adj_pauli_mat)
  have uu: "cnj \<psi> * \<psi> = 1"
  proof -
    have "cnj \<psi> * \<psi> = (e i j * cnj (e i j)) * (e j k * cnj (e j k)) * (e k i * cnj (e k i))" by (simp add: \<psi>_def mult_ac)
    thus ?thesis unfolding u by simp
  qed
  have "Z2 ** P ** adj Z2 + (\<chi> a b. cnj \<psi> * Z1 $ a $ b) ** Q ** adj Z2 + Z2 ** Q ** adj (\<chi> a b. cnj \<psi> * Z1 $ a $ b)
      + (\<chi> a b. cnj \<psi> * Z1 $ a $ b) ** P ** adj (\<chi> a b. cnj \<psi> * Z1 $ a $ b) = mat (complex_of_real (4 / 9 - 4 * (s i j / 3)\<^sup>2))"
    by (rule isometry_triple[OF _ hP iso v2 v3 z3 hZ(1) PQ t1 t2]) (simp add: d)
  hence "(Z2 ** P ** Z2) $ \<alpha> $ \<beta> + cnj \<psi> * (Z1 ** Q ** Z2) $ \<alpha> $ \<beta> + \<psi> * (Z2 ** Q ** Z1) $ \<alpha> $ \<beta> + (cnj \<psi> * \<psi>) * (Z1 ** P ** Z1) $ \<alpha> $ \<beta>
      = mat (complex_of_real (4 / 9 - 4 * (s i j / 3)\<^sup>2)) $ \<alpha> $ \<beta>"
    unfolding adjs hZ scaled_mult_left scaled_mult_right vec_eq_iff by (simp add: mult_ac)
  thus ?thesis unfolding uu by (simp add: add_ac)
qed

text \<open>For three different planes $i,j,k$ the index $1$ stands for the pair $(j,k)$, the index $2$ for
$(k,i)$, and the index $3$ for $(i,j)$.\<close>

definition tri_m :: "('k \<Rightarrow> 'k \<Rightarrow> real) \<Rightarrow> ('k \<Rightarrow> 'k \<Rightarrow> real ^ 3) \<Rightarrow> 'k \<Rightarrow> 'k \<Rightarrow> 'k \<Rightarrow> real" where
  "tri_m s n i j k = triple_m (s k i) (s i j) (n k i) (n i j)"

definition tri_phase :: "('k \<Rightarrow> 'k \<Rightarrow> complex) \<Rightarrow> 'k \<Rightarrow> 'k \<Rightarrow> 'k \<Rightarrow> complex" where
  "tri_phase e i j k = e i j * e j k * e k i"

definition tri_L :: "('k \<Rightarrow> 'k \<Rightarrow> complex) \<Rightarrow> ('k \<Rightarrow> 'k \<Rightarrow> real) \<Rightarrow> ('k \<Rightarrow> 'k \<Rightarrow> real ^ 3) \<Rightarrow> 'k \<Rightarrow> 'k \<Rightarrow> 'k \<Rightarrow> real" where
  "tri_L e s n i j k = triple_L (Re (tri_phase e i j k)) (s j k) (s k i) (s i j) (tri_m s n i j k) (tri_m s n j k i) (tri_m s n k i j)"

text \<open>So \<open>tri_m s n i j k\<close> and \<open>tri_L e s n i j k\<close> belong to the pair $(j,k)$ opposite to $i$.\<close>

lemma tri_phase_cyclic: "tri_phase e j k i = tri_phase e i j k"
  by (simp add: tri_phase_def mult_ac)

lemma triple_equations:
  fixes V :: "'k \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes D: "plane_data V e s n" and iso: "\<And>k. adj (V k) ** V k = mat 1" and d: "CARD('d) = 4"
    and ij: "i \<noteq> j" and jk: "j \<noteq> k" and ki: "k \<noteq> i"
  defines "\<kappa> \<equiv> Re (tri_phase e i j k)" and "\<eta> \<equiv> Im (tri_phase e i j k)"
    and "m1 \<equiv> tri_m s n i j k" and "m2 \<equiv> tri_m s n j k i" and "m3 \<equiv> tri_m s n k i j"
  shows "s j k * (s j k - \<kappa> * m1) + s k i * (s k i - \<kappa> * m2) + s i j * (s i j - \<kappa> * m3) + s i j * tri_L e s n k i j
      + 9 * \<eta> * (n j k \<bullet> (n k i \<times> n i j)) = 0"
    and "(s j k - \<kappa> * m1 + s i j * (m2 - \<kappa> * s k i)) *\<^sub>R n j k + (s k i - \<kappa> * m2 + s i j * (m1 - \<kappa> * s j k)) *\<^sub>R n k i
      - (s i j - \<kappa> * m3) *\<^sub>R n i j
      + \<eta> *\<^sub>R (s j k *\<^sub>R (n k i \<times> n i j) + s k i *\<^sub>R (n i j \<times> n j k) - (2 * s i j) *\<^sub>R (n j k \<times> n k i)) = 0"
proof -
  have p: "tri_phase e i j k = Complex \<kappa> \<eta>" "cnj (tri_phase e i j k) = Complex \<kappa> (- \<eta>)"
    by (simp_all add: \<kappa>_def \<eta>_def complex_eq_iff)
  note M = triple_matrix_identity[OF D iso d ij jk ki, folded tri_phase_def, unfolded p(1) complex_cnj]
  have L: "tri_L e s n k i j = triple_L \<kappa> (s i j) (s j k) (s k i) m3 m1 m2"
  proof -
    have "tri_phase e k i j = tri_phase e i j k" by (simp add: tri_phase_def mult_ac)
    thus ?thesis unfolding tri_L_def m1_def m2_def m3_def \<kappa>_def by simp
  qed
  note R = triple_vector_forms[OF plane_dataD(5)[OF D jk] plane_dataD(5)[OF D ki] M refl refl,
      folded tri_m_def[of s n i j k] tri_m_def[of s n j k i] tri_m_def[of s n k i j], folded m1_def m2_def m3_def]
  show "s j k * (s j k - \<kappa> * m1) + s k i * (s k i - \<kappa> * m2) + s i j * (s i j - \<kappa> * m3) + s i j * tri_L e s n k i j
      + 9 * \<eta> * (n j k \<bullet> (n k i \<times> n i j)) = 0"
    unfolding L by (rule R(1))
  show "(s j k - \<kappa> * m1 + s i j * (m2 - \<kappa> * s k i)) *\<^sub>R n j k + (s k i - \<kappa> * m2 + s i j * (m1 - \<kappa> * s j k)) *\<^sub>R n k i
      - (s i j - \<kappa> * m3) *\<^sub>R n i j
      + \<eta> *\<^sub>R (s j k *\<^sub>R (n k i \<times> n i j) + s k i *\<^sub>R (n i j \<times> n j k) - (2 * s i j) *\<^sub>R (n j k \<times> n k i)) = 0"
    by (rule R(2))
qed

theorem triple_lemma:
  fixes V :: "'k \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes D: "plane_data V e s n" and iso: "\<And>k. adj (V k) ** V k = mat 1" and d: "CARD('d) = 4"
    and ij: "i \<noteq> j" and jk: "j \<noteq> k" and ki: "k \<noteq> i"
  defines "\<kappa> \<equiv> Re (tri_phase e i j k)"
    and "m1 \<equiv> tri_m s n i j k" and "m2 \<equiv> tri_m s n j k i" and "m3 \<equiv> tri_m s n k i j"
    and "L1 \<equiv> tri_L e s n i j k" and "L2 \<equiv> tri_L e s n j k i" and "L3 \<equiv> tri_L e s n k i j"
  shows "s j k * L1 = s i j * L3" and "s k i * L2 = s i j * L3"
    and "L1 *\<^sub>R n j k + L2 *\<^sub>R n k i + L3 *\<^sub>R n i j = 0"
    and "(1 - (s i j)\<^sup>2) * (L3 + (s i j - \<kappa> * m3)) + (m3 - \<kappa> * s i j) * (s j k * m1 + s k i * m2 + 2 * s j k * s k i * s i j) = 0"
    and "(L3 + (s i j - \<kappa> * m3)) * (m1 + s i j * s k i) + (m3 - \<kappa> * s i j) * (s j k + s k i * m3) = 0"
    and "(L3 + (s i j - \<kappa> * m3)) * (m2 + s i j * s j k) + (m3 - \<kappa> * s i j) * (s k i + s j k * m3) = 0"
proof -
  have p1: "tri_phase e j k i = tri_phase e i j k" by (rule tri_phase_cyclic)
  have p2: "tri_phase e k i j = tri_phase e i j k" by (simp add: tri_phase_def mult_ac)
  have L: "L1 = triple_L \<kappa> (s j k) (s k i) (s i j) m1 m2 m3" "L2 = triple_L \<kappa> (s k i) (s i j) (s j k) m2 m3 m1"
    "L3 = triple_L \<kappa> (s i j) (s j k) (s k i) m3 m1 m2"
    unfolding L1_def L2_def L3_def tri_L_def p1 p2 \<kappa>_def m1_def m2_def m3_def by simp_all
  note e3 = triple_equations[OF D iso d ij jk ki] and e1 = triple_equations[OF D iso d jk ki ij, unfolded p1]
    and e2 = triple_equations[OF D iso d ki ij jk, unfolded p2]
  note R = triple_consequences[OF plane_dataD(5)[OF D jk] plane_dataD(5)[OF D ki] plane_dataD(5)[OF D ij],
      of "Re (tri_phase e i j k)" "Im (tri_phase e i j k)",
      folded tri_m_def[of s n i j k] tri_m_def[of s n j k i] tri_m_def[of s n k i j],
      folded \<kappa>_def m1_def m2_def m3_def, folded L]
  note R' = R[OF e3(1)[folded \<kappa>_def m1_def m2_def m3_def L3_def] e1(1)[folded \<kappa>_def m1_def m2_def m3_def L1_def]
      e2(1)[folded \<kappa>_def m1_def m2_def m3_def L2_def] e3(2)[folded \<kappa>_def m1_def m2_def m3_def]
      e1(2)[folded \<kappa>_def m1_def m2_def m3_def] e2(2)[folded \<kappa>_def m1_def m2_def m3_def]]
  show "s j k * L1 = s i j * L3" "s k i * L2 = s i j * L3" "L1 *\<^sub>R n j k + L2 *\<^sub>R n k i + L3 *\<^sub>R n i j = 0"
    "(1 - (s i j)\<^sup>2) * (L3 + (s i j - \<kappa> * m3)) + (m3 - \<kappa> * s i j) * (s j k * m1 + s k i * m2 + 2 * s j k * s k i * s i j) = 0"
    "(L3 + (s i j - \<kappa> * m3)) * (m1 + s i j * s k i) + (m3 - \<kappa> * s i j) * (s j k + s k i * m3) = 0"
    "(L3 + (s i j - \<kappa> * m3)) * (m2 + s i j * s j k) + (m3 - \<kappa> * s i j) * (s k i + s j k * m3) = 0"
    by (rule R')+
qed

end
