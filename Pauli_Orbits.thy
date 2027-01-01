theory Pauli_Orbits
  imports Entanglement_Breaking Decomposition_Phases
begin

section \<open>Orbits of the Pauli group\<close>

text \<open>The index set of $\mathbb C^d$, $d=2^n$, is the group $\mathbb Z_2^n$ with the characters
$\omega_b(u)=(-1)^{b\cdot u}$.  The Pauli matrices act by $(D_{a,b}x)_i=\omega_b(i+a)x_{i+a}$.\<close>

definition binary_group :: "('d \<Rightarrow> 'd \<Rightarrow> 'd) \<Rightarrow> 'd \<Rightarrow> ('d \<Rightarrow> 'd \<Rightarrow> real) \<Rightarrow> bool" where
  "binary_group p z \<omega> \<longleftrightarrow>
     (\<forall>u v. p u v = p v u) \<and> (\<forall>u v w. p (p u v) w = p u (p v w)) \<and> (\<forall>u. p u z = u) \<and> (\<forall>u. p u u = z) \<and>
     (\<forall>b u v. \<omega> b (p u v) = \<omega> b u * \<omega> b v) \<and> (\<forall>b u. \<omega> b u = \<omega> u b) \<and> (\<forall>b u. \<omega> b u = 1 \<or> \<omega> b u = - 1) \<and>
     (\<forall>u. u \<noteq> z \<longrightarrow> (\<exists>b. \<omega> b u = - 1))"

lemma binary_groupD:
  assumes "binary_group p z \<omega>"
  shows "p u v = p v u" "p (p u v) w = p u (p v w)" "p u z = u" "p u u = z" "\<omega> b (p u v) = \<omega> b u * \<omega> b v" "\<omega> b u = \<omega> u b"
    "\<omega> b u = 1 \<or> \<omega> b u = - 1" "u \<noteq> z \<Longrightarrow> \<exists>b. \<omega> b u = - 1"
  using assms unfolding binary_group_def by blast+

theorem binary_group_exists:
  assumes c: "CARD('d::finite) = 2 ^ n"
  shows "\<exists>p (z :: 'd) \<omega>. binary_group p z \<omega>"
proof -
  have "card (Pow {..<n}) = CARD('d)" by (simp add: card_Pow c)
  then obtain e :: "'d \<Rightarrow> nat set" where e: "bij_betw e UNIV (Pow {..<n})"
    using finite_same_card_bij[of "UNIV :: 'd set" "Pow {..<n}"] by auto
  define f where "f = inv_into UNIV e"
  have ef: "e (f A) = A" if "A \<subseteq> {..<n}" for A using that bij_betw_inv_into_right[OF e, of A] by (simp add: f_def)
  have fe: "f (e u) = u" for u using bij_betw_inv_into_left[OF e, of u] by (simp add: f_def)
  have en: "e u \<subseteq> {..<n}" for u using bij_betwE[OF e] by blast
  have fin: "finite (e u)" for u using finite_subset[OF en] by simp
  define p where "p u v = f (e u - e v \<union> (e v - e u))" for u v
  have ep: "e (p u v) = e u - e v \<union> (e v - e u)" for u v unfolding p_def by (rule ef) (use en in blast)
  have eq: "u = v" if "e u = e v" for u v using arg_cong[OF that, of f] by (simp add: fe)
  define \<omega> :: "'d \<Rightarrow> 'd \<Rightarrow> real" where "\<omega> b u = (- 1) ^ card (e b \<inter> e u)" for b u
  have mult: "\<omega> b (p u v) = \<omega> b u * \<omega> b v" for b u v
  proof -
    let ?A = "e b \<inter> e u" and ?B = "e b \<inter> e v"
    have fi: "finite ?A" "finite ?B" using fin by blast+
    have "card ?A = card (?A - ?B) + card (?A \<inter> ?B)" "card ?B = card (?B - ?A) + card (?A \<inter> ?B)"
      using card_Int_Diff[OF fi(1), of ?B] card_Int_Diff[OF fi(2), of ?A] by (simp_all add: Int_commute)
    moreover have "card (e b \<inter> e (p u v)) = card (?A - ?B) + card (?B - ?A)"
    proof -
      have "e b \<inter> e (p u v) = (?A - ?B) \<union> (?B - ?A)" unfolding ep by blast
      moreover have "card ((?A - ?B) \<union> (?B - ?A)) = card (?A - ?B) + card (?B - ?A)"
        by (rule card_Un_disjoint) (use fi in auto)
      ultimately show ?thesis by simp
    qed
    ultimately have "card ?A + card ?B = card (e b \<inter> e (p u v)) + 2 * card (?A \<inter> ?B)" by simp
    hence "(- 1 :: real) ^ (card ?A + card ?B) = (- 1) ^ card (e b \<inter> e (p u v))" by (simp add: power_add power_mult)
    thus ?thesis by (simp add: \<omega>_def power_add)
  qed
  have "binary_group p (f {}) \<omega>"
    unfolding binary_group_def
  proof (intro conjI allI impI)
    fix u v w b
    show "p u v = p v u" by (rule eq) (auto simp: ep)
    show "p (p u v) w = p u (p v w)" by (rule eq) (auto simp: ep)
    show "p u (f {}) = u" by (rule eq) (auto simp: ep ef)
    show "p u u = f {}" by (rule eq) (auto simp: ep ef)
    show "\<omega> b (p u v) = \<omega> b u * \<omega> b v" by (rule mult)
    show "\<omega> b u = \<omega> u b" by (simp add: \<omega>_def Int_commute)
    show "\<omega> b u = 1 \<or> \<omega> b u = - 1" unfolding \<omega>_def by (cases "even (card (e b \<inter> e u))") auto
    assume "u \<noteq> f {}"
    hence "e u \<noteq> {}" using fe by metis
    then obtain i where i: "i \<in> e u" by blast
    hence "{i} \<subseteq> {..<n}" using en by blast
    hence "\<omega> (f {i}) u = - 1" using i by (simp add: \<omega>_def ef)
    thus "\<exists>b. \<omega> b u = - 1" by blast
  qed
  thus ?thesis by blast
qed

lemma shift_sum:
  assumes G: "binary_group p z \<omega>"
  shows "(\<Sum>u\<in>UNIV. F (p u a)) = (\<Sum>u\<in>(UNIV :: 'd::finite set). F u)"
  by (rule sum.reindex_bij_witness[of _ "\<lambda>u. p u a" "\<lambda>u. p u a"]) (simp_all add: binary_groupD(2,3,4)[OF G])

lemma character_sum:
  fixes u :: "'d::finite"
  assumes G: "binary_group p z \<omega>"
  shows "(\<Sum>b\<in>UNIV. \<omega> b u) = (if u = z then real CARD('d) else 0)"
proof (cases "u = z")
  case True
  have "\<omega> b z = 1" for b using binary_groupD(5)[OF G, of b z z] binary_groupD(3)[OF G, of z] binary_groupD(7)[OF G, of b z] by auto
  thus ?thesis using True by simp
next
  case False
  then obtain c where c: "\<omega> c u = - 1" using binary_groupD(8)[OF G] by blast
  have "(\<Sum>b\<in>UNIV. \<omega> b u) = (\<Sum>b\<in>UNIV. \<omega> (p b c) u)" using shift_sum[OF G, of "\<lambda>b. \<omega> b u" c] by simp
  also have "\<dots> = (\<Sum>b\<in>UNIV. - \<omega> b u)"
  proof (rule sum.cong[OF refl])
    fix b show "\<omega> (p b c) u = - \<omega> b u"
      using binary_groupD(5)[OF G, of u b c] c binary_groupD(6)[OF G, of u] by simp
  qed
  finally show ?thesis using False by (simp add: sum_negf)
qed

definition pauli_orbit :: "('d \<Rightarrow> 'd \<Rightarrow> 'd) \<Rightarrow> ('d \<Rightarrow> 'd \<Rightarrow> real) \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> complex ^ 'd \<Rightarrow> complex ^ 'd" where
  "pauli_orbit p \<omega> a b x = (\<chi> i. of_real (\<omega> b (p i a)) * x $ p i a)"

lemma orbit_fourier:
  fixes x :: "complex ^ 'd::finite"
  assumes G: "binary_group p z \<omega>"
  shows "cinner x (pauli_orbit p \<omega> m b x) = (\<Sum>w\<in>UNIV. of_real (\<omega> b w) * (x $ w * cnj (x $ p w m)))"
proof -
  have "cinner x (pauli_orbit p \<omega> m b x) = (\<Sum>i\<in>UNIV. (\<lambda>w. of_real (\<omega> b w) * (x $ w * cnj (x $ p w m))) (p i m))"
    unfolding cinner_def pauli_orbit_def vec_lambda_beta by (intro sum.cong refl) (simp add: binary_groupD(2,3,4)[OF G] mult_ac)
  also have "\<dots> = (\<Sum>w\<in>UNIV. of_real (\<omega> b w) * (x $ w * cnj (x $ p w m)))" by (rule shift_sum[OF G])
  finally show ?thesis .
qed

text \<open>The sum over the group is computed by Fourier inversion.\<close>

lemma orbit_correlation:
  fixes x y :: "complex ^ 'd::finite"
  assumes G: "binary_group p z \<omega>" and nx: "cinner x x = 1" and ny: "cinner y y = 1"
    and H: "\<And>a b. (a, b) \<noteq> (z, z) \<Longrightarrow> cinner x (pauli_orbit p \<omega> a b x) * cnj (cinner y (pauli_orbit p \<omega> a b y)) = of_real \<tau>"
  shows "of_nat CARD('d) * (\<Sum>v\<in>UNIV. x $ p v n * cnj (x $ p (p v n) m) * cnj (y $ v * cnj (y $ p v m)))
      = (if n = z then of_real (real CARD('d) * \<tau>) else 0) + (if m = z then of_real (1 - \<tau>) else 0)"
proof -
  let ?D = "real CARD('d)"
  define A B where "A w = x $ w * cnj (x $ p w m)" and "B w = y $ w * cnj (y $ p w m)" for w
  note D = binary_groupD[OF G]
  have \<omega>z: "\<omega> z u = 1" for u
  proof -
    have "\<omega> u z = \<omega> u z * \<omega> u z" using D(5)[of u z z] D(3)[of z] by simp
    thus ?thesis using D(7)[of u z] D(6)[of u z] by auto
  qed
  have v: "cinner x (pauli_orbit p \<omega> m b x) * cnj (cinner y (pauli_orbit p \<omega> m b y)) = of_real (\<tau> + (if b = z \<and> m = z then 1 - \<tau> else 0))" for b
  proof (cases "b = z \<and> m = z")
    case True
    have "pauli_orbit p \<omega> z z u = u" for u by (simp add: pauli_orbit_def vec_eq_iff D(3) \<omega>z)
    thus ?thesis using True nx ny by simp
  qed (use H[of m b] in auto)
  have "(\<Sum>b\<in>UNIV. of_real (\<omega> b n) * (cinner x (pauli_orbit p \<omega> m b x) * cnj (cinner y (pauli_orbit p \<omega> m b y))))
      = (\<Sum>b\<in>UNIV. \<Sum>v\<in>UNIV. \<Sum>w\<in>UNIV. of_real (\<omega> b (p (p n v) w)) * (A w * cnj (B v)))"
  proof (rule sum.cong[OF refl])
    fix b
    have "of_real (\<omega> b n) * (cinner x (pauli_orbit p \<omega> m b x) * cnj (cinner y (pauli_orbit p \<omega> m b y)))
        = of_real (\<omega> b n) * (cnj (\<Sum>v\<in>UNIV. of_real (\<omega> b v) * B v) * (\<Sum>w\<in>UNIV. of_real (\<omega> b w) * A w))"
      unfolding orbit_fourier[OF G] A_def B_def by (simp only: mult.commute)
    also have "\<dots> = (\<Sum>v\<in>UNIV. \<Sum>w\<in>UNIV. of_real (\<omega> b (p (p n v) w)) * (A w * cnj (B v)))"
      unfolding cnj_sum sum_product unfolding sum_distrib_left by (intro sum.cong refl) (simp add: D(5) mult_ac)
    finally show "of_real (\<omega> b n) * (cinner x (pauli_orbit p \<omega> m b x) * cnj (cinner y (pauli_orbit p \<omega> m b y)))
        = (\<Sum>v\<in>UNIV. \<Sum>w\<in>UNIV. of_real (\<omega> b (p (p n v) w)) * (A w * cnj (B v)))" .
  qed
  also have "\<dots> = (\<Sum>v\<in>UNIV. \<Sum>w\<in>UNIV. \<Sum>b\<in>UNIV. of_real (\<omega> b (p (p n v) w)) * (A w * cnj (B v)))" by (rule sum_rotate)
  also have "\<dots> = (\<Sum>v\<in>UNIV. \<Sum>w\<in>UNIV. of_real (\<Sum>b\<in>UNIV. \<omega> b (p (p n v) w)) * (A w * cnj (B v)))"
    unfolding of_real_sum sum_distrib_right ..
  also have "\<dots> = (\<Sum>v\<in>UNIV. of_nat CARD('d) * (A (p v n) * cnj (B v)))"
  proof (rule sum.cong[OF refl])
    fix v
    have "p (p n v) w = z \<longleftrightarrow> p v n = w" for w using D(1-4) by metis
    hence "(\<Sum>w\<in>UNIV. of_real (\<Sum>b\<in>UNIV. \<omega> b (p (p n v) w)) * (A w * cnj (B v))) = (\<Sum>w\<in>UNIV. if p v n = w then of_nat CARD('d) * (A w * cnj (B v)) else 0)"
      unfolding character_sum[OF G] by (intro sum.cong refl) simp
    thus "(\<Sum>w\<in>UNIV. of_real (\<Sum>b\<in>UNIV. \<omega> b (p (p n v) w)) * (A w * cnj (B v))) = of_nat CARD('d) * (A (p v n) * cnj (B v))" by simp
  qed
  finally have "of_nat CARD('d) * (\<Sum>v\<in>UNIV. A (p v n) * cnj (B v)) = (\<Sum>b\<in>UNIV. complex_of_real (\<omega> b n * (\<tau> + (if b = z \<and> m = z then 1 - \<tau> else 0))))"
    unfolding v sum_distrib_left by (simp only: of_real_mult)
  also have "\<dots> = of_real ((\<Sum>b\<in>UNIV. \<omega> b n) * \<tau> + (\<Sum>b\<in>UNIV. if b = z then \<omega> b n * (if m = z then 1 - \<tau> else 0) else 0))"
    unfolding sum_distrib_right sum.distrib[symmetric] of_real_sum by (intro sum.cong refl) (simp add: distrib_left)
  also have "\<dots> = (if n = z then of_real (?D * \<tau>) else 0) + (if m = z then of_real (1 - \<tau>) else 0)"
    unfolding character_sum[OF G] by (simp add: \<omega>z)
  finally show ?thesis unfolding A_def B_def .
qed

subsection \<open>Decompositions from orbits\<close>

lemma orbit_entries:
  fixes x y :: "complex ^ 'd::finite"
  assumes G: "binary_group p z \<omega>" and nx: "cinner x x = 1" and ny: "cinner y y = 1"
    and H: "\<And>a b. (a, b) \<noteq> (z, z) \<Longrightarrow> cinner x (pauli_orbit p \<omega> a b x) * cnj (cinner y (pauli_orbit p \<omega> a b y)) = of_real \<tau>"
  defines "R \<equiv> \<lambda>a b. outer (pauli_orbit p \<omega> a b x) (pauli_orbit p \<omega> a b y)"
  shows "(\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. R a b $ i $ j * cnj (R a b $ k $ l))
      = of_real (1 - \<tau>) * (if i = k \<and> j = l then 1 else 0) + of_real (real CARD('d) * \<tau>) * (if i = j \<and> k = l then 1 else 0)"
proof -
  note D = binary_groupD[OF G]
  let ?s = "p (p i j) (p k l)"
  define T where "T a = x $ p i a * cnj (y $ p j a) * cnj (x $ p k a) * y $ p l a" for a
  have t: "R a b $ i $ j * cnj (R a b $ k $ l) = of_real (\<omega> b ?s) * T a" for a b
  proof -
    have sq: "\<omega> b a * \<omega> b a = 1" using D(7)[of b a] by auto
    have "\<omega> b (p i a) * \<omega> b (p j a) * (\<omega> b (p k a) * \<omega> b (p l a)) = \<omega> b ?s * ((\<omega> b a * \<omega> b a) * (\<omega> b a * \<omega> b a))"
      unfolding D(5) by (simp only: mult_ac)
    hence w: "\<omega> b (p i a) * \<omega> b (p j a) * (\<omega> b (p k a) * \<omega> b (p l a)) = \<omega> b ?s" unfolding sq by simp
    have "R a b $ i $ j * cnj (R a b $ k $ l) = of_real (\<omega> b (p i a) * \<omega> b (p j a) * (\<omega> b (p k a) * \<omega> b (p l a))) * T a"
      unfolding R_def outer_def pauli_orbit_def vec_lambda_beta T_def by (simp add: mult_ac)
    thus ?thesis unfolding w .
  qed
  have S: "(\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. R a b $ i $ j * cnj (R a b $ k $ l)) = of_real (if ?s = z then real CARD('d) else 0) * (\<Sum>a\<in>UNIV. T a)"
    unfolding t sum_distrib_right[symmetric] of_real_sum[symmetric] character_sum[OF G] sum_distrib_left ..
  have i1: "p u v = z \<longleftrightarrow> u = v" for u v using D(1-4) by metis
  show ?thesis
  proof (cases "?s = z")
    case False
    hence "(i = k \<and> j = l) = False" "(i = j \<and> k = l) = False" using i1 by (auto simp: D(4))
    thus ?thesis unfolding S using False by (simp only: if_False) simp
  next
    case True
    define m n where "m = p i k" and "n = p i j"
    have n: "n = p k l" using True i1 by (simp add: n_def)
    have jl: "p j l = m" using n unfolding n_def m_def using D(1-4) by metis
    have ij: "i = p j n" and kj: "k = p (p j n) m" and lj: "l = p j m" using jl n unfolding n_def m_def using D(1-4) by metis+
    have "(\<Sum>a\<in>UNIV. T a) = (\<Sum>a\<in>UNIV. (\<lambda>v. x $ p v n * cnj (x $ p (p v n) m) * cnj (y $ v * cnj (y $ p v m))) (p a j))"
    proof (rule sum.cong[OF refl])
      fix a
      have "p i a = p (p a j) n" "p k a = p (p (p a j) n) m" "p l a = p (p a j) m" "p j a = p a j"
        using ij kj lj D(1,2) by metis+
      thus "T a = (\<lambda>v. x $ p v n * cnj (x $ p (p v n) m) * cnj (y $ v * cnj (y $ p v m))) (p a j)" by (simp add: T_def mult_ac)
    qed
    also have "\<dots> = (\<Sum>v\<in>UNIV. x $ p v n * cnj (x $ p (p v n) m) * cnj (y $ v * cnj (y $ p v m)))" by (rule shift_sum[OF G])
    finally have "(\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. R a b $ i $ j * cnj (R a b $ k $ l))
        = (if n = z then of_real (real CARD('d) * \<tau>) else 0) + (if m = z then of_real (1 - \<tau>) else 0)"
      unfolding S using True orbit_correlation[OF G nx ny H, of n m] by simp
    moreover have "n = z \<longleftrightarrow> i = j \<and> k = l" using i1[of i j] i1[of k l] n by (auto simp: n_def)
    moreover have "m = z \<longleftrightarrow> i = k \<and> j = l" using i1[of i k] i1[of j l] jl by (auto simp: m_def)
    ultimately show ?thesis by simp
  qed
qed

lemma depolarizing_from_entries:
  fixes R :: "'i::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes e: "\<And>i j k l. (\<Sum>m\<in>UNIV. R m $ i $ j * cnj (R m $ k $ l))
      = (if i = k \<and> j = l then 1 else 0) + of_real t * (if i = j \<and> k = l then 1 else 0)"
  shows "depolarizing_map t X = (\<Sum>m\<in>UNIV. R m ** X ** adj (R m))"
proof -
  have "(\<Sum>m\<in>UNIV. R m ** X ** adj (R m)) $ i $ k = depolarizing_map t X $ i $ k" for i k
  proof -
    have "(R m ** X ** adj (R m)) $ i $ k = (\<Sum>l\<in>UNIV. \<Sum>j\<in>UNIV. X $ j $ l * (R m $ i $ j * cnj (R m $ k $ l)))" for m
      unfolding matrix_matrix_mult_def adj_def vec_lambda_beta sum_distrib_right by (intro sum.cong refl) (simp only: mult_ac)
    hence "(\<Sum>m\<in>UNIV. R m ** X ** adj (R m)) $ i $ k = (\<Sum>m\<in>UNIV. \<Sum>l\<in>UNIV. \<Sum>j\<in>UNIV. X $ j $ l * (R m $ i $ j * cnj (R m $ k $ l)))" by simp
    also have "\<dots> = (\<Sum>l\<in>UNIV. \<Sum>j\<in>UNIV. \<Sum>m\<in>UNIV. X $ j $ l * (R m $ i $ j * cnj (R m $ k $ l)))" by (rule sum_rotate)
    also have "\<dots> = (\<Sum>l\<in>UNIV. \<Sum>j\<in>UNIV. (if j = l then (if i = k then X $ j $ l else 0) else 0) + (if i = j then (if k = l then of_real t * X $ j $ l else 0) else 0))"
      unfolding sum_distrib_left[symmetric] e by (intro sum.cong refl) (simp add: algebra_simps)
    also have "\<dots> = (if i = k then trace X else 0) + of_real t * X $ i $ k"
      unfolding sum.distrib by (simp add: trace_def)
    finally show ?thesis by (simp add: depolarizing_map_def mat_def scaleR_conv_of_real[of _ "_ :: complex"])
  qed
  thus ?thesis by (simp add: vec_eq_iff)
qed

theorem orbit_decomposition:
  fixes x y :: "complex ^ 'd::finite"
  assumes G: "binary_group p z \<omega>" and nx: "cinner x x = 1" and ny: "cinner y y = 1" and dt: "real CARD('d) + t > 0"
    and H: "\<And>a b. (a, b) \<noteq> (z, z) \<Longrightarrow> cinner x (pauli_orbit p \<omega> a b x) * cnj (cinner y (pauli_orbit p \<omega> a b y)) = of_real (t / (real CARD('d) + t))"
  shows "depolarizing_map t X = (\<Sum>(a, b)\<in>UNIV. (let R = sqrt ((real CARD('d) + t) / real CARD('d)) *\<^sub>R outer (pauli_orbit p \<omega> a b x) (pauli_orbit p \<omega> a b y) in R ** X ** adj R))"
proof -
  let ?D = "real CARD('d)"
  define r where "r = sqrt ((?D + t) / ?D)"
  define R where "R m = (case m of (a, b) \<Rightarrow> r *\<^sub>R outer (pauli_orbit p \<omega> a b x) (pauli_orbit p \<omega> a b y))" for m
  have r2: "r * r = (?D + t) / ?D" unfolding r_def using dt by simp
  have "depolarizing_map t X = (\<Sum>m\<in>UNIV. R m ** X ** adj (R m))"
  proof (rule depolarizing_from_entries)
    fix i j k l
    have "(\<Sum>m\<in>UNIV. R m $ i $ j * cnj (R m $ k $ l)) = of_real (r * r) * (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. outer (pauli_orbit p \<omega> a b x) (pauli_orbit p \<omega> a b y) $ i $ j * cnj (outer (pauli_orbit p \<omega> a b x) (pauli_orbit p \<omega> a b y) $ k $ l))"
      unfolding sum_pair sum_distrib_left R_def by (simp add: scaleR_conv_of_real[of _ "_ :: complex"] mult_ac)
    also have "\<dots> = of_real (r * r * (1 - t / (?D + t))) * (if i = k \<and> j = l then 1 else 0) + of_real (r * r * (?D * (t / (?D + t)))) * (if i = j \<and> k = l then 1 else 0)"
    proof -
      have "(\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. outer (pauli_orbit p \<omega> a b x) (pauli_orbit p \<omega> a b y) $ i $ j * cnj (outer (pauli_orbit p \<omega> a b x) (pauli_orbit p \<omega> a b y) $ k $ l))
          = of_real (1 - t / (?D + t)) * (if i = k \<and> j = l then 1 else 0) + of_real (?D * (t / (?D + t))) * (if i = j \<and> k = l then 1 else 0)"
        by (rule orbit_entries[OF G nx ny H])
      thus ?thesis by (simp only: of_real_mult distrib_left mult.assoc)
    qed
    also have "r * r * (1 - t / (?D + t)) = 1"
    proof -
      have "1 - t / (?D + t) = ?D / (?D + t)" using dt by (simp add: field_simps)
      thus ?thesis unfolding r2 using dt by simp
    qed
    also have "r * r * (?D * (t / (?D + t))) = t" unfolding r2 using dt by simp
    finally show "(\<Sum>m\<in>UNIV. R m $ i $ j * cnj (R m $ k $ l)) = (if i = k \<and> j = l then 1 else 0) + of_real t * (if i = j \<and> k = l then 1 else 0)" by simp
  qed
  thus ?thesis unfolding R_def r_def Let_def by (simp add: case_prod_unfold)
qed

end
