theory Diagonal_Systems
  imports Separated_Triples
begin

section \<open>Channels that map an orthonormal basis to the lines of an orthonormal basis\<close>

text \<open>Here $Me_i=\alpha_i(M)f_i$ for $M\in\mathcal K$, with orthonormal bases $e$ and $f$. This section treats functionals
$\alpha_1,\alpha_2,\alpha_3$ of which no two are parallel.\<close>

definition orthonormal :: "(3 \<Rightarrow> complex ^ 3) \<Rightarrow> bool" where
  "orthonormal e \<longleftrightarrow> (\<forall>i j. cinner (e i) (e j) = (if i = j then 1 else 0))"

lemma orthonormalD: "orthonormal e \<Longrightarrow> cinner (e i) (e j) = (if i = j then 1 else 0)"
  by (simp add: orthonormal_def)

lemma three_indices: "i \<noteq> j \<Longrightarrow> i \<noteq> l \<Longrightarrow> j \<noteq> l \<Longrightarrow> p = i \<or> p = j \<or> p = l" for i j l p :: 3
  using exhaust_3[of i] exhaust_3[of j] exhaust_3[of l] exhaust_3[of p] by auto

lemma sum_three: "i \<noteq> j \<Longrightarrow> i \<noteq> l \<Longrightarrow> j \<noteq> l \<Longrightarrow> (\<Sum>p\<in>UNIV. g p) = g i + g j + g l" for g :: "3 \<Rightarrow> complex" and i j l :: 3
proof -
  assume h: "i \<noteq> j" "i \<noteq> l" "j \<noteq> l"
  hence U: "(UNIV :: 3 set) = {i, j, l}" using three_indices[OF h] by blast
  show ?thesis by (subst U) (use h in \<open>simp add: add.assoc\<close>)
qed

lemma other_indices: "\<exists>j l. i \<noteq> j \<and> i \<noteq> l \<and> j \<noteq> l" for i :: 3
proof -
  have d: "(1 :: 3) \<noteq> 2" "(1 :: 3) \<noteq> 3" "(2 :: 3) \<noteq> 3" by simp_all
  from exhaust_3[of i] show ?thesis using d by metis
qed

lemma third_index: "i \<noteq> j \<Longrightarrow> \<exists>l. i \<noteq> l \<and> j \<noteq> l" for i j :: 3
  using other_indices[of i] by metis

lemma orthonormal_expansion:
  assumes e: "orthonormal e" and h: "i \<noteq> j" "i \<noteq> l" "j \<noteq> l"
  shows "v = cinner (e i) v *s e i + cinner (e j) v *s e j + cinner (e l) v *s e l"
proof -
  note o = orthonormalD[OF e]
  obtain c where c: "\<And>v. v = cinner (e i) v *s e i + cinner (e j) v *s e j + cinner c v *s c"
    using third_vector[of "e i" "e j"] o h(1) by (metis (full_types))
  have l: "e l = cinner c (e l) *s c" by (subst c) (use h in \<open>simp add: o\<close>)
  let ?w = "v - (cinner (e i) v *s e i + cinner (e j) v *s e j + cinner (e l) v *s e l)"
  have w: "cinner (e i) ?w = 0" "cinner (e j) ?w = 0" "cinner (e l) ?w = 0" using h by (simp_all add: cinner_diff cinner_plus cinner_scale_right o)
  have wc: "?w = cinner c ?w *s c" by (subst c) (simp only: w vec.scale_zero_left add_0_left)
  have "cnj (cinner c (e l)) * cinner c ?w = 0" using w(3) by (subst (asm) l) (simp only: cinner_scale_left)
  moreover have "cinner c (e l) \<noteq> 0"
  proof
    assume "cinner c (e l) = 0"
    hence "e l = 0" using l by simp
    thus False using o[of l l] by simp
  qed
  ultimately have "cinner c ?w = 0" by simp
  hence "?w = 0" using wc by simp
  thus ?thesis by simp
qed

definition diagonal_system :: "('k::finite \<Rightarrow> complex ^ 3 ^ 3) \<Rightarrow> (3 \<Rightarrow> complex ^ 3) \<Rightarrow> (3 \<Rightarrow> complex ^ 3) \<Rightarrow> bool" where
  "diagonal_system A e f \<longleftrightarrow> channel A \<and> orthonormal e \<and> orthonormal f \<and> (\<forall>i. \<forall>M\<in>kraus_space A. M *v e i = cinner (f i) (M *v e i) *s f i)"

lemma diagonal_systemD:
  assumes "diagonal_system A e f"
  shows "channel A" "orthonormal e" "orthonormal f" "\<And>i M. M \<in> kraus_space A \<Longrightarrow> M *v e i = cinner (f i) (M *v e i) *s f i"
  using assms unfolding diagonal_system_def by blast+

lemma not_rigid_diagonal:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes s: "splits A x" and r: "\<not> rigid A x"
  shows "\<exists>e f. diagonal_system A e f"
proof -
  note ch = splitsD(1)[OF s]
  obtain u v where uv: "cinner u u = 1" "cinner v v = 1" "cinner x u = 0" "cinner x v = 0" "separated A u v" using not_rigid[OF s r] by blast
  have n: "x \<noteq> 0" "u \<noteq> 0" "v \<noteq> 0" using splitsD(4)[OF s] uv(1,2) by auto
  have sx: "separated A x u" "separated A x v" using splitsD(3)[OF s] uv(3,4) by blast+
  obtain a where a: "pure_image A x a" using separated_triple_pure[OF ch sx uv(5) n] by blast
  obtain b where b: "pure_image A u b" using separated_triple_pure[OF ch separated_sym[OF sx(1)] uv(5) sx(2) n(2,1,3)] by blast
  obtain c where c: "pure_image A v c" using separated_triple_pure[OF ch separated_sym[OF sx(2)] separated_sym[OF uv(5)] sx(1) n(3,1,2)] by blast
  have o: "cinner a b = 0" "cinner a c = 0" "cinner b c = 0" using both_pure_separated[OF ch] a b c sx uv(5) by blast+
  have xuv: "cinner u v = 0" by (rule separated_orthogonal[OF ch uv(5)])
  define e where "e i = (if i = 1 then x else if i = 2 then u else v)" for i :: 3
  define f where "f i = (if i = 1 then a else if i = 2 then b else c)" for i :: 3
  have "orthonormal e" unfolding orthonormal_def forall_3 e_def
    using splitsD(2)[OF s] uv xuv cinner_zero_flip[OF uv(3)] cinner_zero_flip[OF uv(4)] cinner_zero_flip[OF xuv] by simp
  moreover have "orthonormal f" unfolding orthonormal_def forall_3 f_def
    using pure_imageD(2)[OF a] pure_imageD(2)[OF b] pure_imageD(2)[OF c] o cinner_zero_flip[OF o(1)] cinner_zero_flip[OF o(2)] cinner_zero_flip[OF o(3)] by simp
  moreover have "M *v e i = cinner (f i) (M *v e i) *s f i" if "M \<in> kraus_space A" for i M
    using exhaust_3[of i] pure_imageD(3)[OF a that] pure_imageD(3)[OF b that] pure_imageD(3)[OF c that] unfolding e_def f_def by auto
  ultimately show ?thesis using ch unfolding diagonal_system_def by blast
qed

lemma entry_sum:
  fixes W M N :: "complex ^ 3 ^ 3"
  assumes e: "orthonormal e"
  shows "cinner p ((M ** W ** adj N) *v q) = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. cinner (e i) (W *v e j) * cinner p (M *v e i) * cinner (N *v e j) q)"
proof -
  have d: "(1 :: 3) \<noteq> 2" "(1 :: 3) \<noteq> 3" "(2 :: 3) \<noteq> 3" by simp_all
  show ?thesis
    by (subst matrix_coordinates[OF orthonormal_expansion[OF e d], of W])
      (simp add: sum_3 mult_add mult_mscale sandwich_outer matrix_vector_linear cinner_outer cinner_plus cinner_scale_right algebra_simps)
qed

lemma trace_sum:
  fixes W P Q :: "complex ^ 3 ^ 3"
  assumes e: "orthonormal e"
  shows "trace (P ** W ** adj Q) = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. cinner (e i) (W *v e j) * cinner (Q *v e j) (P *v e i))"
proof -
  have d: "(1 :: 3) \<noteq> 2" "(1 :: 3) \<noteq> 3" "(2 :: 3) \<noteq> 3" by simp_all
  show ?thesis unfolding trace_coordinates[OF orthonormal_expansion[OF e d], of P W Q] by (simp add: sum_3)
qed

lemma matrix_zero_entries:
  fixes W :: "complex ^ 3 ^ 3"
  assumes e: "orthonormal e" and z: "\<And>i j. cinner (e i) (W *v e j) = 0"
  shows "W = 0"
proof -
  have d: "(1 :: 3) \<noteq> 2" "(1 :: 3) \<noteq> 3" "(2 :: 3) \<noteq> 3" by simp_all
  show ?thesis by (subst matrix_coordinates[OF orthonormal_expansion[OF e d], of W]) (simp add: z)
qed

lemma diagonal_first:
  assumes D: "diagonal_system A e f"
  shows "W \<in> complement A 1 \<longleftrightarrow> (\<forall>M\<in>kraus_space A. \<forall>N\<in>kraus_space A. (\<Sum>i\<in>UNIV. cinner (e i) (W *v e i) * cinner (f i) (M *v e i) * cnj (cinner (f i) (N *v e i))) = 0)"
proof -
  have "trace (M ** W ** adj N) = (\<Sum>i\<in>UNIV. cinner (e i) (W *v e i) * cinner (f i) (M *v e i) * cnj (cinner (f i) (N *v e i)))"
    if MN: "M \<in> kraus_space A" "N \<in> kraus_space A" for M N
  proof -
    have "cinner (N *v e j) (M *v e i) = (if i = j then cinner (f i) (M *v e i) * cnj (cinner (f i) (N *v e i)) else 0)" for i j
      by (subst diagonal_systemD(4)[OF D MN(1)], subst diagonal_systemD(4)[OF D MN(2)])
        (simp add: cinner_scale_left cinner_scale_right orthonormalD[OF diagonal_systemD(3)[OF D]])
    thus ?thesis unfolding trace_sum[OF diagonal_systemD(2)[OF D]] by (simp only: sum_3) (simp add: mult.assoc)
  qed
  thus ?thesis unfolding first_complement by simp
qed

definition independent_functionals :: "('k::finite \<Rightarrow> complex ^ 3 ^ 3) \<Rightarrow> (3 \<Rightarrow> complex ^ 3) \<Rightarrow> (3 \<Rightarrow> complex ^ 3) \<Rightarrow> 3 \<Rightarrow> 3 \<Rightarrow> bool" where
  "independent_functionals A e f i j \<longleftrightarrow> (\<exists>M\<in>kraus_space A. cinner (f i) (M *v e i) = 1 \<and> cinner (f j) (M *v e j) = 0)"

lemma parallel_functionals: "\<not> independent_functionals A e f i j \<Longrightarrow> \<exists>k. \<forall>M\<in>kraus_space A. cinner (f i) (M *v e i) = k * cinner (f j) (M *v e j)"
  using functional_split[OF subspace_kraus_space, of "\<lambda>M. cinner (f i) (M *v e i)" "\<lambda>M. cinner (f j) (M *v e j)" A]
  unfolding independent_functionals_def image_functional by blast

lemma independent_zero:
  assumes i: "independent_functionals A e f i j" "independent_functionals A e f j i"
    and z: "\<And>M. M \<in> kraus_space A \<Longrightarrow> a * cinner (f i) (M *v e i) + b * cinner (f j) (M *v e j) = 0"
  shows "a = 0" "b = 0"
  using i z unfolding independent_functionals_def by fastforce+

lemma crossing_by_entries:
  fixes W :: "complex ^ 3 ^ 3"
  assumes e: "orthonormal e" and h: "i \<noteq> j" "i \<noteq> l" "j \<noteq> l"
    and z: "cinner (e i) (W *v e i) = 0" "cinner (e j) (W *v e j) = 0" "cinner (e l) (W *v e l) = 0" "cinner (e j) (W *v e l) = 0" "cinner (e l) (W *v e j) = 0"
  shows "W \<in> crossing (e i)"
proof -
  note o = orthonormalD[OF e]
  let ?r = "cnj (cinner (e i) (W *v e j)) *s e j + cnj (cinner (e i) (W *v e l)) *s e l" and ?s = "cinner (e j) (W *v e i) *s e j + cinner (e l) (W *v e i) *s e l"
  have "W = outer (e i) ?r + outer ?s (e i)"
    by (rule trans[OF matrix_coordinates[OF orthonormal_expansion[OF e h], of W]]) (simp add: z outer_def vec_eq_iff algebra_simps)
  moreover have "cinner (e i) ?r = 0" "cinner (e i) ?s = 0" using h by (simp_all add: cinner_plus cinner_scale_right o)
  ultimately show ?thesis using crossingI by metis
qed

lemma independent_first:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes D: "diagonal_system A e f" and ind: "\<And>i j. i \<noteq> j \<Longrightarrow> independent_functionals A e f i j" and W: "W \<in> complement A 1"
  shows "cinner (e i) (W *v e i) = 0"
proof -
  obtain j l where h: "i \<noteq> j" "i \<noteq> l" "j \<noteq> l" using other_indices[of i] by blast
  obtain M where M: "M \<in> kraus_space A" "cinner (f i) (M *v e i) = 1" "cinner (f j) (M *v e j) = 0" using ind[OF h(1)] unfolding independent_functionals_def by blast
  obtain N where N: "N \<in> kraus_space A" "cinner (f i) (N *v e i) = 1" "cinner (f l) (N *v e l) = 0" using ind[OF h(2)] unfolding independent_functionals_def by blast
  have "(\<Sum>i\<in>UNIV. cinner (e i) (W *v e i) * cinner (f i) (M *v e i) * cnj (cinner (f i) (N *v e i))) = 0" using W M(1) N(1) unfolding diagonal_first[OF D] by blast
  thus ?thesis unfolding sum_three[OF h] by (simp add: M N)
qed

theorem independent_diagonal:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 3 ^ 3"
  assumes D: "diagonal_system A e f" and ind: "\<And>i j. i \<noteq> j \<Longrightarrow> independent_functionals A e f i j" and d: "2 \<le> mspace.dim (complement A 3)"
  shows "complement A 2 = complement A 1 \<or> complement A 3 = complement A 2"
proof -
  note ch = diagonal_systemD(1)[OF D] and e = diagonal_systemD(2)[OF D] and f = diagonal_systemD(3)[OF D] and im = diagonal_systemD(4)[OF D]
  note oe = orthonormalD[OF e] and "of" = orthonormalD[OF f]
  have sub: "complement A 2 \<subseteq> complement A 1" "complement A 3 \<subseteq> complement A 2" by (rule complement_decreasing[OF ch], simp)+
  define \<alpha> where "\<alpha> i M = cinner (f i) (M *v e i)" for i :: 3 and M
  define v where "v k i = cinner (e k) (f i)" for k i :: 3
  define w where "w W i j = cinner (e i) (W *v e j)" for W :: "complex ^ 3 ^ 3" and i j :: 3
  have dual: "\<exists>M\<in>kraus_space A. \<alpha> i M = 1 \<and> \<alpha> j M = 0" if "i \<noteq> j" for i j :: 3 using ind[OF that] unfolding independent_functionals_def \<alpha>_def .
  have two: "a = 0 \<and> b = 0" if "i \<noteq> j" "\<And>M. M \<in> kraus_space A \<Longrightarrow> a * \<alpha> i M + b * \<alpha> j M = 0" for a b and i j :: 3
    using independent_zero[OF ind[OF that(1)] ind[OF that(1)[symmetric]]] that(2) unfolding \<alpha>_def by blast
  have N1: "W \<in> complement A 1 \<longleftrightarrow> (\<forall>i. w W i i = 0)" for W
  proof
    assume W: "W \<in> complement A 1"
    show "\<forall>i. w W i i = 0" unfolding w_def using independent_first[OF D ind W] by blast
  next
    assume "\<forall>i. w W i i = 0"
    thus "W \<in> complement A 1" unfolding diagonal_first[OF D] w_def by simp
  qed
  have entry: "cinner (e k) ((M ** W ** adj N) *v e m) = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. w W i j * (v k i * \<alpha> i M) * cnj (v m j * \<alpha> j N))"
    if "M \<in> kraus_space A" "N \<in> kraus_space A" for k m M N W
  proof -
    have "cinner (e k) (M *v e i) = v k i * \<alpha> i M" "cinner (N *v e i) (e m) = cnj (v m i * \<alpha> i N)" for i
      using im[OF that(1), of i] im[OF that(2), of i] cinner_commute[of "N *v e i" "e m"] unfolding v_def \<alpha>_def
      by (metis cinner_scale_right mult.commute)+
    thus ?thesis unfolding entry_sum[OF e] w_def by simp
  qed
  have N2: "(\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. w W i j * (v k i * \<alpha> i M) * cnj (v k j * \<alpha> j N)) = 0"
    if "W \<in> complement A 2" "M \<in> kraus_space A" "N \<in> kraus_space A" for W k M N
  proof -
    have "M ** W ** adj N \<in> complement A 1" by (rule kraus_space_image[OF _ that(2,3)]) (use that(1) in \<open>simp add: numeral_2_eq_2\<close>)
    hence "w (M ** W ** adj N) k k = 0" unfolding N1 by blast
    thus ?thesis unfolding w_def entry[OF that(2,3)] .
  qed
  have rel: "w W j i * v k j * cnj (v k i) = 0 \<and> w W l i * v k l * cnj (v k i) = 0"
    if W: "W \<in> complement A 2" and h: "i \<noteq> j" "i \<noteq> l" "j \<noteq> l" and z: "w W i l * v k i * cnj (v k l) = 0" "w W j l * v k j * cnj (v k l) = 0" for W k i j l
  proof (rule two[OF h(3)])
    fix M assume M: "M \<in> kraus_space A"
    obtain N where N: "N \<in> kraus_space A" "\<alpha> i N = 1" "\<alpha> j N = 0" using dual[OF h(1)] by blast
    have dz: "w W p p = 0" for p using W sub(1) N1 by blast
    have z': "w W i l * (v k i * \<alpha> i M) * cnj (v k l * \<alpha> l N) = 0" "w W j l * (v k j * \<alpha> j M) * cnj (v k l * \<alpha> l N) = 0" using z by auto
    from N2[OF W M N(1), of k]
    have "w W j i * (v k j * \<alpha> j M) * cnj (v k i) + w W l i * (v k l * \<alpha> l M) * cnj (v k i) = 0"
      unfolding sum_three[OF h] z' N by (simp add: dz)
    thus "w W j i * v k j * cnj (v k i) * \<alpha> j M + w W l i * v k l * cnj (v k i) * \<alpha> l M = 0" by (simp add: mult_ac)
  qed
  have pair: "w W i j = 0" if W: "W \<in> complement A 2" and h: "i \<noteq> j" "i \<noteq> l" "j \<noteq> l" and k: "v k l = 0" "v k i \<noteq> 0" "v k j \<noteq> 0" for W k i j l
    using rel[OF W h(1)[symmetric] h(3,2), of k] k by simp
  have single_phase: "\<theta> \<noteq> 0" if "f i = \<theta> *s e k" for \<theta> and i k :: 3 using "of"[of i i] that by auto
  have nosingle: "\<exists>m. m \<noteq> k \<and> v m i \<noteq> 0" if "\<not> (\<exists>\<theta>. f i = \<theta> *s e k)" for i k
  proof (rule ccontr)
    assume n: "\<not> ?thesis"
    obtain m l where h: "k \<noteq> m" "k \<noteq> l" "m \<noteq> l" using other_indices[of k] by blast
    have "f i = v k i *s e k" using orthonormal_expansion[OF e h, of "f i"] n h unfolding v_def by (metis add.right_neutral vec.scale_zero_left)
    thus False using that by blast
  qed
  show ?thesis
  proof (cases "\<exists>k i \<theta>. f i = \<theta> *s e k")
    case none: False
    have "mspace.dim (complement A 2) \<le> 2"
    proof (cases "\<exists>k. \<forall>p. v k p \<noteq> 0")
      case True
      then obtain k where k: "\<And>p. v k p \<noteq> 0" by blast
      have d: "(1 :: 3) \<noteq> 2" "(1 :: 3) \<noteq> 3" "(2 :: 3) \<noteq> 3" by simp_all
      show ?thesis
      proof (rule dim_two_functionals[OF subspace_perp, where f = "\<lambda>W. w W 1 3" and g = "\<lambda>W. w W 2 3"])
        fix W assume W: "W \<in> complement A 2" "w W 1 3 = 0" "w W 2 3 = 0"
        have "w W 2 1 = 0" "w W 3 1 = 0" using rel[OF W(1) d, of k] W(2,3) k by simp_all
        moreover have "w W 1 2 = 0" "w W 3 2 = 0" using rel[OF W(1) d(1)[symmetric] d(3,2), of k] W(2,3) k by simp_all
        moreover have "w W p p = 0" for p using W(1) sub(1) N1 by blast
        ultimately have "\<forall>p q. w W p q = 0" unfolding forall_3 using W(2,3) by simp
        thus "W = 0" unfolding w_def by (intro matrix_zero_entries[OF e]) blast
      qed (simp_all add: w_def image_functional)
    next
      case False
      have "W = 0" if W: "W \<in> complement A 2" for W
      proof (rule matrix_zero_entries[OF e])
        fix i j :: 3
        show "cinner (e i) (W *v e j) = 0"
        proof (cases "i = j")
          case True thus ?thesis using W sub(1) N1[of W] unfolding w_def by blast
        next
          case ij: False
          obtain l where l: "i \<noteq> l" "j \<noteq> l" using third_index[OF ij] by blast
          obtain a where a: "v a i \<noteq> 0" using nosingle[of i 1] none by blast
          obtain a' where a': "a' \<noteq> a" "v a' i \<noteq> 0" using nosingle[of i a] none by blast
          obtain b where b: "v b j \<noteq> 0" using nosingle[of j 1] none by blast
          obtain b' where b': "b' \<noteq> b" "v b' j \<noteq> 0" using nosingle[of j b] none by blast
          have "a = b \<or> a = b' \<or> a' = b \<or> a' = b'" using a'(1) b'(1) exhaust_3[of a] exhaust_3[of a'] exhaust_3[of b] exhaust_3[of b'] by auto
          then obtain k where k: "v k i \<noteq> 0" "v k j \<noteq> 0" using a a' b b' by blast
          have "v k l = 0" using False k three_indices[OF ij l] by metis
          from pair[OF W ij l this k] show ?thesis unfolding w_def .
        qed
      qed
      thus ?thesis by (intro dim_two_functionals[OF subspace_perp, where f = "\<lambda>W. w W 1 3" and g = "\<lambda>W. w W 1 3"]) (simp_all add: w_def image_functional)
    qed
    from small_dimension_end[OF ch d this] show ?thesis ..
  next
    case True
    then obtain k i \<theta> where \<theta>: "f i = \<theta> *s e k" by blast
    have \<theta>0: "\<theta> \<noteq> 0" by (rule single_phase[OF \<theta>])
    have vi: "v m i = (if m = k then \<theta> else 0)" for m unfolding v_def \<theta> by (simp add: cinner_scale_right oe)
    have vk: "v k p = 0" if "p \<noteq> i" for p
    proof -
      have "cnj \<theta> * cinner (e k) (f p) = 0" using "of"[of i p] that unfolding \<theta> cinner_scale_left by simp
      thus ?thesis unfolding v_def using \<theta>0 by simp
    qed
    show ?thesis
    proof (cases "\<forall>p. \<exists>m \<theta>. f p = \<theta> *s e m")
      case True
      have one: "v m p = 0 \<or> v m q = 0" if "p \<noteq> q" for m p q
      proof -
        obtain a s where a: "f p = s *s e a" using True by blast
        obtain b t where b: "f q = t *s e b" using True by blast
        have "a \<noteq> b"
        proof
          assume "a = b"
          hence "cinner (f p) (f q) = cnj s * t" unfolding a b by (simp add: cinner_scale_left cinner_scale_right oe)
          thus False using "of"[of p q] that single_phase[OF a] single_phase[OF b] by simp
        qed
        thus ?thesis unfolding v_def a b by (simp add: cinner_scale_right oe)
      qed
      have "complement A 1 \<subseteq> complement A 2"
      proof
        fix W assume W: "W \<in> complement A 1"
        have "A a ** W ** adj (A b) \<in> complement A 1" for a b
          unfolding N1
        proof
          fix m :: 3
          have zt: "w W p q * (v m p * \<alpha> p (A a)) * cnj (v m q * \<alpha> q (A b)) = 0" for p q :: 3
            using W one[of p q m] unfolding N1 by (cases "p = q") auto
          thus "w (A a ** W ** adj (A b)) m m = 0" unfolding w_def[of "A a ** W ** adj (A b)"] entry[OF kraus_in_space kraus_in_space] zt by simp
        qed
        hence "W \<in> complement A (Suc 1)" unfolding perp_power_system_Suc by blast
        thus "W \<in> complement A 2" by (simp add: numeral_2_eq_2)
      qed
      thus ?thesis using sub(1) by blast
    next
      case notall: False
      obtain j l where h: "i \<noteq> j" "i \<noteq> l" "j \<noteq> l" using other_indices[of i] by blast
      have spread: "v m p \<noteq> 0" if p: "p \<noteq> i" and m: "m \<noteq> k" for p m
      proof
        assume z: "v m p = 0"
        obtain n where n: "k \<noteq> n" "m \<noteq> n" using third_index[OF m[symmetric]] by blast
        have fp: "f p = v n p *s e n" using orthonormal_expansion[OF e m[symmetric] n, of "f p"] z vk[OF p] unfolding v_def by simp
        obtain q where q: "i \<noteq> q" "p \<noteq> q" using third_index[OF p[symmetric]] by blast
        have "cnj (v n p) * cinner (e n) (f q) = 0" using "of"[of p q] q(2) by (subst (asm) fp) (simp add: cinner_scale_left)
        hence "v n q = 0" using single_phase[OF fp] unfolding v_def by simp
        hence "f q = v m q *s e m" using orthonormal_expansion[OF e m[symmetric] n, of "f q"] vk[OF q(1)[symmetric]] unfolding v_def by simp
        hence "\<forall>r. \<exists>m \<theta>. f r = \<theta> *s e m" using \<theta> fp three_indices[OF p[symmetric] q] by metis
        thus False using notall by blast
      qed
      obtain m n where mn: "k \<noteq> m" "k \<noteq> n" "m \<noteq> n" using other_indices[of k] by blast
      have cr: "W \<in> crossing (e i)" if W: "W \<in> complement A 2" for W
      proof (rule crossing_by_entries[OF e h])
        have vm: "v m i = 0" "v m j \<noteq> 0" "v m l \<noteq> 0" using vi mn(1) spread[OF h(1)[symmetric] mn(1)[symmetric]] spread[OF h(2)[symmetric] mn(1)[symmetric]] by simp_all
        show "cinner (e j) (W *v e l) = 0" using pair[OF W h(3) h(1)[symmetric] h(2)[symmetric] vm(1,2,3)] unfolding w_def .
        show "cinner (e l) (W *v e j) = 0" using pair[OF W h(3)[symmetric] h(2)[symmetric] h(1)[symmetric] vm(1,3,2)] unfolding w_def .
      qed (use W sub(1) N1[of W] in \<open>unfold w_def, blast\<close>)+
      show ?thesis
      proof (cases "k = i")
        case True
        have "separated A (e i) u" if u: "cinner (e i) u = 0" for u
        proof -
          have "u = cinner (e j) u *s e j + cinner (e l) u *s e l" using orthonormal_expansion[OF e h, of u] u by simp
          moreover have "separated A (e i) (e p)" if "p \<noteq> i" for p
            unfolding separated_def by (intro ballI, subst im, assumption, subst im, assumption) (use that in \<open>simp add: cinner_scale_left cinner_scale_right "of"\<close>)
          ultimately show ?thesis using separated_combination h by metis
        qed
        hence s: "splits A (e i)" unfolding splits_def using ch oe[of i i] by simp
        have "pure_image A (e i) (\<theta> *s e i)" unfolding \<theta>[unfolded True, symmetric] pure_image_def using im "of"[of i i] oe[of i i] by auto
        from fixed_line_crossing[OF s this, of 3] have "complement A 2 \<subseteq> complement A 3" using cr by blast
        thus ?thesis using sub(2) by blast
      next
        case ki: False
        obtain b where b: "i \<noteq> b" "k \<noteq> b" using third_index[OF ki[symmetric]] by blast
        have row: "w W i j = 0 \<and> w W i l = 0" if W: "W \<in> complement A 3" for W
        proof -
          obtain M where M: "M \<in> kraus_space A" "\<alpha> i M = 1" using dual[OF h(1)] by blast
          have "cnj (w W i j * cnj (v b j)) = 0 \<and> cnj (w W i l * cnj (v b l)) = 0"
          proof (rule two[OF h(3)])
            fix N assume N: "N \<in> kraus_space A"
            have "M ** W ** adj N \<in> complement A 2" by (rule kraus_space_image[OF _ M(1) N]) (use W in \<open>simp add: numeral_3_eq_3 numeral_2_eq_2\<close>)
            from crossing_entry[OF cr[OF this], of "e k" "e b"]
            have "cinner (e k) ((M ** W ** adj N) *v e b) = 0" using ki b by (simp add: oe)
            hence "(\<Sum>p\<in>UNIV. \<Sum>q\<in>UNIV. w W p q * (v k p * \<alpha> p M) * cnj (v b q * \<alpha> q N)) = 0" unfolding entry[OF M(1) N] .
            hence "\<theta> * (w W i j * cnj (v b j * \<alpha> j N) + w W i l * cnj (v b l * \<alpha> l N)) = 0"
              unfolding sum_three[OF h] using h b by (simp add: vk vi M(2) algebra_simps)
            hence "w W i j * cnj (v b j * \<alpha> j N) + w W i l * cnj (v b l * \<alpha> l N) = 0" using \<theta>0 by simp
            from arg_cong[OF this, of cnj]
            show "cnj (w W i j * cnj (v b j)) * \<alpha> j N + cnj (w W i l * cnj (v b l)) * \<alpha> l N = 0" by (simp add: mult_ac)
          qed
          thus ?thesis using spread[OF h(1)[symmetric] b(2)[symmetric]] spread[OF h(2)[symmetric] b(2)[symmetric]] by simp
        qed
        have "W = 0" if W: "W \<in> complement A 3" for W
        proof -
          have W2: "W \<in> complement A 2" using W sub(2) by blast
          have "w (adj W) i j = 0 \<and> w (adj W) i l = 0" by (rule row[OF perp_power_system_adj[OF W]])
          hence c1: "w W j i = 0" "w W l i = 0" unfolding w_def cinner_adj_right using cinner_zero_flip by blast+
          have "cinner (e i) (e j) = 0" "cinner (e i) (e l) = 0" using h by (simp_all add: oe)
          hence c2: "w W j l = 0" "w W l j = 0" "w W p p = 0" for p using crossing_entry[OF cr[OF W2]] W2 sub(1) N1[of W] unfolding w_def by blast+
          have "w W p q = 0" for p q using three_indices[OF h, of p] three_indices[OF h, of q] row[OF W] c1 c2 by auto
          thus "W = 0" unfolding w_def by (rule matrix_zero_entries[OF e])
        qed
        hence "complement A 3 \<subseteq> mspace.span {0}" using mspace.span_zero by blast
        hence "mspace.dim (complement A 3) \<le> card {0 :: complex ^ 3 ^ 3}" by (intro mspace.dim_le_card) simp_all
        thus ?thesis using d by simp
      qed
    qed
  qed
qed

end
