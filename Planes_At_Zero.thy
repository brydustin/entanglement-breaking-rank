theory Planes_At_Zero
  imports Plane_Families
begin

section \<open>Planes that meet at $t=0$\<close>

text \<open>Two unbiased orthonormal bases of $\mathbb C^4$ give a family with (F1)--(F5) for $t=0$ in which planes meet.  The second
basis consists of the columns of a sign matrix, divided by two.\<close>

definition sign_entry :: "nat \<Rightarrow> nat \<Rightarrow> int" where
  "sign_entry i j = [[1, 1, 1, 1], [1, - 1, 1, - 1], [1, 1, - 1, - 1], [1, - 1, - 1, 1]] ! i ! j"

definition scaled_entry :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> int" where
  "scaled_entry i j p b = (if b then sign_entry i j * sign_entry p j - (if p = i then 1 else 0) else (if p = i then 1 else 0))"

lemma sign_products:
  "list_all (\<lambda>i. list_all (\<lambda>j. (\<Sum>p\<leftarrow>[0..<4]. sign_entry p i * sign_entry p j) = (if i = j then 4 else 0)) [0..<4]) [0..<4]"
  by code_simp

lemma scaled_sums:
  "list_all (\<lambda>p. list_all (\<lambda>q. list_all (\<lambda>b. list_all (\<lambda>c.
     (\<Sum>i\<leftarrow>[0..<4]. \<Sum>j\<leftarrow>[0..<4]. scaled_entry i j p b * scaled_entry i j q c) = (if p = q \<and> b = c then (if b then 12 else 4) else 0))
     [True, False]) [True, False]) [0..<4]) [0..<4]"
  by code_simp

lemma scaled_columns:
  "list_all (\<lambda>i. list_all (\<lambda>j. list_all (\<lambda>k. list_all (\<lambda>l. 
     (\<Sum>p\<leftarrow>[0..<4]. scaled_entry i j p False * scaled_entry k l p False) = (if i = k then 1 else 0) \<and>
     (\<Sum>p\<leftarrow>[0..<4]. scaled_entry i j p False * scaled_entry k l p True) = (if i = k then 0 else sign_entry k l * sign_entry i l) \<and>
     (\<Sum>p\<leftarrow>[0..<4]. scaled_entry i j p True * scaled_entry k l p False) = (if i = k then 0 else sign_entry i j * sign_entry k j) \<and>
     (\<Sum>p\<leftarrow>[0..<4]. scaled_entry i j p True * scaled_entry k l p True) = (if i = k then (if j = l then 3 else - 1)
        else (if j = l then 2 * sign_entry i j * sign_entry k j else - sign_entry i j * sign_entry k j - sign_entry k l * sign_entry i l)))
     [0..<4]) [0..<4]) [0..<4]) [0..<4]"
  by code_simp

definition scaled_minor :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int" where
  "scaled_minor i j p q = scaled_entry i j p False * scaled_entry i j q True - scaled_entry i j p True * scaled_entry i j q False"

lemma scaled_triple_sums:
  "list_all (\<lambda>(p, q). list_all (\<lambda>u. list_all (\<lambda>v. list_all (\<lambda>b. list_all (\<lambda>c.
     (\<Sum>j\<leftarrow>[0..<4]. \<Sum>i\<leftarrow>[0..<4]. if i = p \<or> i = q then scaled_entry i j u b * scaled_entry i j v c * (sign_entry i j * (if i = p then sign_entry q j else - sign_entry p j)) else 0)
       = (if b = c then 0 else if b then - 4 else 4) * ((if u = p \<and> v = q then 1 else 0) - (if u = q \<and> v = p then 1 else 0)))
     [True, False]) [True, False]) [0..<4]) [0..<4]) [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]"
  by code_simp

lemma scaled_minor_if:
  "p \<noteq> q \<Longrightarrow> x * scaled_minor i j p q = (if i = p \<or> i = q then x * (sign_entry i j * (if i = p then sign_entry q j else - sign_entry p j)) else 0)"
  by (auto simp: scaled_minor_def scaled_entry_def)

definition index4 :: "4 \<Rightarrow> nat" where
  "index4 i = (if i = 1 then 1 else if i = 2 then 2 else if i = 3 then 3 else 0)"

lemma index4: "index4 i < 4" "index4 i = index4 j \<longleftrightarrow> i = j"
proof -
  show "index4 i < 4" by (simp add: index4_def)
  have "\<forall>i j. index4 i = index4 j \<longleftrightarrow> i = j" unfolding forall_4 by (simp add: index4_def)
  thus "index4 i = index4 j \<longleftrightarrow> i = j" by blast
qed

lemma sum_index4: "(\<Sum>i\<in>UNIV. f (index4 i)) = (\<Sum>i\<leftarrow>[0..<4]. f i)" for f :: "nat \<Rightarrow> int"
  by (simp add: sum_4 index4_def upt_rec numeral_eq_Suc)

lemma list_allD: "list_all P [0..<4] \<Longrightarrow> P (index4 i)"
  using index4(1)[of i] by (simp add: list_all_iff)

definition hadamard_entry :: "4 \<times> 4 \<Rightarrow> 4 \<Rightarrow> bool \<Rightarrow> int" where
  "hadamard_entry k p b = scaled_entry (index4 (fst k)) (index4 (snd k)) (index4 p) b"

lemma sum_over_pairs: "(\<Sum>k\<in>UNIV. h k) = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. h (i, j))" for h :: "'a::finite \<times> 'b::finite \<Rightarrow> int"
  by (simp add: sum.cartesian_product flip: UNIV_Times_UNIV)

lemma hadamard_triples:
  "(\<Sum>k\<in>UNIV. hadamard_entry k u b * hadamard_entry k v c * (hadamard_entry k p False * hadamard_entry k q True - hadamard_entry k p True * hadamard_entry k q False))
    = (if b = c then 0 else if b then - 4 else 4) * ((if u = p \<and> v = q then 1 else 0) - (if u = q \<and> v = p then 1 else 0))"
proof -
  define T where "T p q = (\<Sum>k\<in>UNIV. hadamard_entry k u b * hadamard_entry k v c * (hadamard_entry k p False * hadamard_entry k q True - hadamard_entry k p True * hadamard_entry k q False))" for p q
  define W where "W p q = (if b = c then 0 else if b then - 4 else 4) * ((if u = p \<and> v = q then 1 else 0) - (if u = q \<and> v = p then 1 else 0 :: int))" for p q
  have anti: "T q p = - T p q" "W q p = - W p q" for p q
    unfolding T_def W_def sum_negf[symmetric] by (intro sum.cong refl, simp add: algebra_simps) simp
  have less: "T p q = W p q" if "index4 p < index4 q" for p q
  proof -
    let ?p = "index4 p" and ?q = "index4 q" and ?u = "index4 u" and ?v = "index4 v"
    have pq: "(?p, ?q) \<in> set [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]" using that index4(1)[of q] by auto
    have "T p q = (\<Sum>j\<in>UNIV. \<Sum>i\<in>UNIV. scaled_entry (index4 i) (index4 j) ?u b * scaled_entry (index4 i) (index4 j) ?v c * scaled_minor (index4 i) (index4 j) ?p ?q)"
      unfolding T_def hadamard_entry_def scaled_minor_def sum_over_pairs fst_conv snd_conv by (rule sum.swap)
    also have "\<dots> = (\<Sum>j\<leftarrow>[0..<4]. \<Sum>i\<leftarrow>[0..<4]. scaled_entry i j ?u b * scaled_entry i j ?v c * scaled_minor i j ?p ?q)"
      unfolding sum_index4[where f = "\<lambda>i. scaled_entry i _ _ _ * _ i"] sum_index4[symmetric] ..
    also have "\<dots> = W p q"
    proof -
      have b: "b \<in> set [True, False]" "c \<in> set [True, False]" "?u \<in> set [0..<4]" "?v \<in> set [0..<4]" using index4(1) by auto
      have ne: "?p \<noteq> ?q" using that by simp
      show ?thesis
        using scaled_triple_sums[unfolded list_all_iff, THEN bspec, OF pq, unfolded prod.case, THEN bspec, OF b(3), THEN bspec, OF b(4), THEN bspec, OF b(1), THEN bspec, OF b(2)]
        unfolding scaled_minor_if[OF ne] W_def index4(2) .
    qed
    finally show ?thesis .
  qed
  have "T p q = W p q"
  proof (cases "index4 p" "index4 q" rule: linorder_cases)
    case equal
    hence "p = q" using index4(2) by blast
    thus ?thesis using anti[of p p] by simp
  next
    case greater
    thus ?thesis using less[of q p] anti[of p q] by simp
  qed (rule less)
  thus ?thesis unfolding T_def W_def .
qed

lemma hadamard_pairs: "(\<Sum>k\<in>UNIV. hadamard_entry k p b * hadamard_entry k q c) = (if p = q \<and> b = c then (if b then 12 else 4) else 0)"
proof -
  have m: "b \<in> set [True, False]" "c \<in> set [True, False]" "index4 p \<in> set [0..<4]" "index4 q \<in> set [0..<4]" using index4(1) by auto
  have "(\<Sum>k\<in>UNIV. hadamard_entry k p b * hadamard_entry k q c) = (\<Sum>i\<leftarrow>[0..<4]. \<Sum>j\<leftarrow>[0..<4]. scaled_entry i j (index4 p) b * scaled_entry i j (index4 q) c)"
    unfolding hadamard_entry_def sum_over_pairs fst_conv snd_conv sum_index4[symmetric] ..
  thus ?thesis
    using scaled_sums[unfolded list_all_iff, THEN bspec, OF m(3), THEN bspec, OF m(4), THEN bspec, OF m(1), THEN bspec, OF m(2)] unfolding index4(2) by simp
qed

definition hsign :: "4 \<Rightarrow> 4 \<Rightarrow> int" where "hsign i j = sign_entry (index4 i) (index4 j)"

lemma hsign: "hsign i j = 1 \<or> hsign i j = - 1" by (simp add: hsign_def sign_entry_def index4_def)

lemma hadamard_columns:
  shows "(\<Sum>p\<in>UNIV. hadamard_entry (i, j) p False * hadamard_entry (k, l) p False) = (if i = k then 1 else 0)"
    and "(\<Sum>p\<in>UNIV. hadamard_entry (i, j) p False * hadamard_entry (k, l) p True) = (if i = k then 0 else hsign k l * hsign i l)"
    and "(\<Sum>p\<in>UNIV. hadamard_entry (i, j) p True * hadamard_entry (k, l) p False) = (if i = k then 0 else hsign i j * hsign k j)"
    and "(\<Sum>p\<in>UNIV. hadamard_entry (i, j) p True * hadamard_entry (k, l) p True) = (if i = k then (if j = l then 3 else - 1)
        else (if j = l then 2 * hsign i j * hsign k j else - hsign i j * hsign k j - hsign k l * hsign i l))"
  using list_allD[OF list_allD[OF list_allD[OF list_allD[OF scaled_columns, of i], of j], of k], of l]
  unfolding hadamard_entry_def fst_conv snd_conv hsign_def index4(2) sum_index4[symmetric] by blast+

lemma scale_cases:
  fixes \<beta> \<beta>' :: 2 and q x :: real
  assumes q: "q * q = 1 / 3"
  shows "(if \<beta> = 1 then 1 else q) * (if \<beta>' = 1 then 1 else q) * q * real_of_int ((if (\<beta> \<noteq> 1) = (\<beta>' \<noteq> 1) then 0 else if \<beta> \<noteq> 1 then - 4 else 4) * e)
    = (if \<beta> = \<beta>' then 0 else if \<beta> = 1 then 1 else - 1) * (4 / 3) * real_of_int e"
proof -
  have "1 * q * q * real_of_int (4 * e) = (q * q) * (4 * real_of_int e)" "q * 1 * q * real_of_int (- 4 * e) = (q * q) * (- 4 * real_of_int e)" by simp_all
  hence m: "1 * q * q * real_of_int (4 * e) = 1 * (4 / 3) * real_of_int e" "q * 1 * q * real_of_int (- 4 * e) = - 1 * (4 / 3) * real_of_int e" unfolding q by simp_all
  consider "\<beta> = 1" "\<beta>' = 1" | "\<beta> = 1" "\<beta>' = 2" | "\<beta> = 2" "\<beta>' = 1" | "\<beta> = 2" "\<beta>' = 2" using exhaust_2 by blast
  thus ?thesis
  proof cases
    case 2 show ?thesis using m(1) unfolding 2 by simp
  next
    case 3 show ?thesis using m(2) unfolding 3 by simp
  qed simp_all
qed

definition meeting_plane :: "4 \<times> 4 \<Rightarrow> complex ^ 2 ^ 4" where
  "meeting_plane k = (\<chi> p \<beta>. of_real ((if \<beta> = 1 then 1 else 1 / sqrt 3) * real_of_int (hadamard_entry k p (\<beta> \<noteq> 1))))"

theorem meeting_planes_at_zero:
  "plane_family 0 meeting_plane" "meeting_plane (i, j) $ p $ 1 = meeting_plane (i, l) $ p $ 1"
proof -
  define w :: "2 \<Rightarrow> real" where "w \<beta> = (if \<beta> = 1 then 1 else 1 / sqrt 3)" for \<beta>
  have V: "meeting_plane k $ p $ \<beta> = of_real (w \<beta> * real_of_int (hadamard_entry k p (\<beta> \<noteq> 1)))" for k p \<beta> by (simp add: meeting_plane_def w_def)
  have w3: "1 / sqrt 3 * (1 / sqrt 3) = 1 / (3 :: real)" by simp
  have two: "\<beta> = 1 \<or> \<beta> = 2" for \<beta> :: 2 using exhaust_2 by blast
  have gram: "(adj (meeting_plane j) ** meeting_plane k) $ \<alpha> $ \<beta> = of_real (w \<alpha> * w \<beta> * real_of_int (\<Sum>p\<in>UNIV. hadamard_entry j p (\<alpha> \<noteq> 1) * hadamard_entry k p (\<beta> \<noteq> 1)))" for j k \<alpha> \<beta>
    unfolding matrix_matrix_mult_def adj_def vec_lambda_beta V complex_cnj_complex_of_real of_int_sum sum_distrib_left of_real_sum
    by (intro sum.cong refl) simp
  have iso: "adj (meeting_plane k) ** meeting_plane k = mat 1" for k
  proof -
    obtain i j where k: "k = (i, j)" by (cases k)
    show ?thesis unfolding vec_eq_iff gram k forall_2 by (simp add: hadamard_columns w_def mat_def w3)
  qed
  have pair: "\<exists>e s a b c. cmod e = 1 \<and> a\<^sup>2 + b\<^sup>2 + c\<^sup>2 = 1 / (real CARD(4) - 1) + s\<^sup>2 \<and>
        (\<forall>\<alpha> \<beta>. (adj (meeting_plane x) ** meeting_plane y) $ \<alpha> $ \<beta> = e * pauli_form s a b c $ \<alpha> $ \<beta>) \<and>
        (s + c) * (s + 2 * nu CARD(4) 0 * sqrt (1 - (nu CARD(4) 0)\<^sup>2) * a + (2 * (nu CARD(4) 0)\<^sup>2 - 1) * c) = tau CARD(4) 0"
    if "x \<noteq> y" for x y
  proof -
    obtain i j k l where xy: "x = (i, j)" "y = (k, l)" by (cases x; cases y)
    have t: "tau CARD(4) 0 = 0" by (simp add: tau_def)
    have n: "(nu CARD(4) 0)\<^sup>2 = 1 / 4" by (simp add: nu_def)
    have r: "(1 / sqrt 3)\<^sup>2 = 1 / (3 :: real)" by (simp add: power_divide)
    show ?thesis
    proof (cases "i = k")
      case True
      hence "j \<noteq> l" using that xy by simp
      thus ?thesis unfolding t n xy gram forall_2 using True
        by (intro exI[of _ 1] exI[of _ "1 / 3"] exI[of _ 0] exI[of _ 0] exI[of _ "2 / 3"]) (simp add: hadamard_columns w_def w3 complex_eq_iff power2_eq_square)
    next
      case False
      define u v where "u = real_of_int (hsign i j * hsign k j)" and "v = real_of_int (hsign k l * hsign i l)"
      have uv: "u = 1 \<or> u = - 1" "v = 1 \<or> v = - 1" unfolding u_def v_def using hsign[of i j] hsign[of k j] hsign[of k l] hsign[of i l] by auto
      have g: "(adj (meeting_plane x) ** meeting_plane y) $ 1 $ 1 = 0" "(adj (meeting_plane x) ** meeting_plane y) $ 1 $ 2 = of_real (v / sqrt 3)"
        "(adj (meeting_plane x) ** meeting_plane y) $ 2 $ 1 = of_real (u / sqrt 3)"
        "(adj (meeting_plane x) ** meeting_plane y) $ 2 $ 2 = of_real ((if j = l then 2 * u else - u - v) / 3)"
        unfolding gram xy using False by (simp_all add: hadamard_columns w_def u_def v_def w3 field_simps)
      show ?thesis
      proof (cases "j = l \<or> u = v")
        case True
        define s where "s = (if j = l then 1 / 3 else - 1 / 3 :: real)"
        have vu: "v = u" using True unfolding u_def v_def by (auto simp: mult.commute)
        have s: "s\<^sup>2 = 1 / 9" by (simp add: s_def power2_eq_square)
        show ?thesis unfolding t n forall_2 g vu
        proof (intro exI conjI)
          show "cmod (of_real u) = 1" using uv(1) by auto
          show "(1 / sqrt 3)\<^sup>2 + 0\<^sup>2 + (- s)\<^sup>2 = 1 / (real CARD(4) - 1) + s\<^sup>2" unfolding r by simp
          show "0 = complex_of_real u * pauli_form s (1 / sqrt 3) 0 (- s) $ 1 $ 1" by (simp add: complex_eq_iff)
          show "complex_of_real (u / sqrt 3) = complex_of_real u * pauli_form s (1 / sqrt 3) 0 (- s) $ 1 $ 2" by (simp add: complex_eq_iff)
          show "complex_of_real (u / sqrt 3) = complex_of_real u * pauli_form s (1 / sqrt 3) 0 (- s) $ 2 $ 1" by (simp add: complex_eq_iff)
          show "complex_of_real ((if j = l then 2 * u else - u - u) / 3) = complex_of_real u * pauli_form s (1 / sqrt 3) 0 (- s) $ 2 $ 2" by (simp add: complex_eq_iff s_def)
          show "(s + - s) * (s + 2 * nu (real CARD(4)) 0 * sqrt (1 - 1 / 4) * (1 / sqrt 3) + (2 * (1 / 4) - 1) * - s) = 0" by simp
        qed
      next
        case False
        hence vu: "v = - u" and jl: "j \<noteq> l" using uv by auto
        show ?thesis unfolding t n forall_2 g vu
        proof (intro exI conjI)
          show "cmod (- \<i> * of_real u) = 1" using uv(1) by auto
          show "0\<^sup>2 + (1 / sqrt 3)\<^sup>2 + 0\<^sup>2 = 1 / (real CARD(4) - 1) + 0\<^sup>2" unfolding r by simp
          show "0 = - \<i> * complex_of_real u * pauli_form 0 0 (1 / sqrt 3) 0 $ 1 $ 1" by (simp add: complex_eq_iff)
          show "complex_of_real (- u / sqrt 3) = - \<i> * complex_of_real u * pauli_form 0 0 (1 / sqrt 3) 0 $ 1 $ 2" by (simp add: complex_eq_iff)
          show "complex_of_real (u / sqrt 3) = - \<i> * complex_of_real u * pauli_form 0 0 (1 / sqrt 3) 0 $ 2 $ 1" by (simp add: complex_eq_iff)
          show "complex_of_real ((if j = l then 2 * u else - u - - u) / 3) = - \<i> * complex_of_real u * pauli_form 0 0 (1 / sqrt 3) 0 $ 2 $ 2" using jl by (simp add: complex_eq_iff)
          show "(0 + 0) * (0 + 2 * nu (real CARD(4)) 0 * sqrt (1 - 1 / 4) * 0 + (2 * (1 / 4) - 1) * 0) = (0 :: real)" by simp
        qed
      qed
    qed
  qed
  have second: "(\<Sum>k\<in>UNIV. meeting_plane k $ i $ \<beta> * cnj (meeting_plane k $ i' $ \<beta>')) = (if i = i' \<and> \<beta> = \<beta>' then of_nat CARD(4) else 0)" for i i' \<beta> \<beta>'
  proof -
    have "(\<Sum>k\<in>UNIV. meeting_plane k $ i $ \<beta> * cnj (meeting_plane k $ i' $ \<beta>')) = of_real (w \<beta> * w \<beta>' * real_of_int (\<Sum>k\<in>UNIV. hadamard_entry k i (\<beta> \<noteq> 1) * hadamard_entry k i' (\<beta>' \<noteq> 1)))"
      unfolding V complex_cnj_complex_of_real of_int_sum sum_distrib_left of_real_sum by (intro sum.cong refl) simp
    moreover have "complex_of_real (sqrt 3) * of_real (sqrt 3) = 3" by (simp flip: of_real_mult)
    ultimately show ?thesis unfolding hadamard_pairs using two[of \<beta>] two[of \<beta>'] by (auto simp: w_def)
  qed
  have third: "(\<Sum>k\<in>UNIV. meeting_plane k $ i $ \<beta> * meeting_plane k $ j $ \<beta>' * cnj (minor2 (meeting_plane k) p q))
        = sgn2 \<beta> \<beta>' * of_real (real CARD(4) / (real CARD(4) - 1)) * ((if i = p \<and> j = q then 1 else 0) - (if i = q \<and> j = p then 1 else 0))" for i j \<beta> \<beta>' p q
  proof -
    have "(\<Sum>k\<in>UNIV. meeting_plane k $ i $ \<beta> * meeting_plane k $ j $ \<beta>' * cnj (minor2 (meeting_plane k) p q))
        = of_real (w \<beta> * w \<beta>' * (1 / sqrt 3) * real_of_int (\<Sum>k\<in>UNIV. hadamard_entry k i (\<beta> \<noteq> 1) * hadamard_entry k j (\<beta>' \<noteq> 1) *
            (hadamard_entry k p False * hadamard_entry k q True - hadamard_entry k p True * hadamard_entry k q False)))"
      unfolding minor2_def V complex_cnj_diff complex_cnj_mult complex_cnj_complex_of_real of_int_sum sum_distrib_left of_real_sum
      by (intro sum.cong refl) (simp add: w_def algebra_simps)
    also have "\<dots> = sgn2 \<beta> \<beta>' * of_real (real CARD(4) / (real CARD(4) - 1)) * ((if i = p \<and> j = q then 1 else 0) - (if i = q \<and> j = p then 1 else 0))"
    proof -
      define e where "e = (if i = p \<and> j = q then 1 else 0) - (if i = q \<and> j = p then 1 else 0 :: int)"
      have e: "(if i = p \<and> j = q then 1 else 0) - (if i = q \<and> j = p then 1 else 0) = complex_of_int e"
        unfolding e_def of_int_diff if_distrib[of complex_of_int] of_int_1 of_int_0 ..
      have "w \<beta> * w \<beta>' * (1 / sqrt 3) * real_of_int ((if (\<beta> \<noteq> 1) = (\<beta>' \<noteq> 1) then 0 else if \<beta> \<noteq> 1 then - 4 else 4) * e)
          = (if \<beta> = \<beta>' then 0 else if \<beta> = 1 then 1 else - 1) * (4 / 3) * real_of_int e"
        unfolding w_def by (rule scale_cases[OF w3])
      hence "complex_of_real (w \<beta> * w \<beta>' * (1 / sqrt 3) * real_of_int ((if (\<beta> \<noteq> 1) = (\<beta>' \<noteq> 1) then 0 else if \<beta> \<noteq> 1 then - 4 else 4) * e))
          = of_real ((if \<beta> = \<beta>' then 0 else if \<beta> = 1 then 1 else - 1) * (4 / 3) * real_of_int e)" by (rule arg_cong[where f = complex_of_real])
      also have "\<dots> = sgn2 \<beta> \<beta>' * of_real (real CARD(4) / (real CARD(4) - 1)) * complex_of_int e" by (simp add: sgn2_def)
      finally show ?thesis unfolding hadamard_triples e e_def[symmetric] .
    qed
    finally show ?thesis .
  qed
  show "plane_family 0 meeting_plane" unfolding plane_family_def using iso pair second third by blast
  show "meeting_plane (i, j) $ p $ 1 = meeting_plane (i, l) $ p $ 1" by (simp add: meeting_plane_def hadamard_entry_def scaled_entry_def)
qed

end
