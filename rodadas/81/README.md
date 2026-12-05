# Rodada 81 · Troca de dois vértices do núcleo e posições críticas de Hall

A conjectura de Sumner pede uma cópia de cada árvore orientada de ordem $n\ge 2$ em todo torneio de ordem $2n-2$. Na rodada 80, mover um pai terminal e seu único vizinho no núcleo bastava nos quatro exemplos estudados. Nesta rodada caracterizamos essa troca, provamos uma condição suficiente de ganho e construímos uma instância da etapa residual H3 que exige mudar um vértice mais interno. A conjectura e a existência da imersão sob as hipóteses gerais de H3 continuam abertas. [Enunciado principal](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) · [H3](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3) · [Rodada 80](../80/README.md)

## Quando recolocar o vizinho custa uma folha

Fixe uma colocação legal do núcleo. Permita mover o pai terminal $q$ e seu vizinho $r$, mantendo todas as outras imagens. Coloque $q$ em uma posição $z$ desocupada pelo núcleo fixo e deixe $r$ por colocar. Quando $r$ não tem folhas anexas, cada folha já tem uma lista de candidatos. Seja $K_z$ o maior número de folhas que essas listas admitem simultaneamente e $Y_z$ o conjunto de posições legais para $r$. O teste inclui a posição antiga de $r$ como possível destino de $q$ e permite reatribuir todas as folhas.

Para um conjunto $J$ de folhas, seja $N(J)$ a união das listas. Os conjuntos de deficiência máxima $|J|-|N(J)|$ são fechados por união. Logo existe um único maior deles por inclusão, $J_z^*$. Escreva $F_z=N(J_z^*)$. Remover a posição $y$ reduz o posto exatamente em uma unidade se e somente se $y\in F_z$. A prova usa o critério de Hall parcial da R80 e vale para qualquer família finita de listas.

Assim, a troca acomoda $k$ folhas com $q$ em $z$ se e somente se

$$
k\le K_z
\quad\text{e}\quad
\exists y\in Y_z,\qquad k<K_z\ \text{ou}\ y\notin F_z.
$$

Em particular, se o núcleo inicial tem posto máximo $m$ entre **todas** as colocações legais e $Y_z$ é não vazio, então $K_z\le m+1$. Quando $K_z=m+1$, necessariamente $Y_z\subseteq F_z$. O conjunto crítico é comum a todas as saídas de um mesmo $z$. Ele pode mudar com $z$. Para um vizinho que também tem folhas, o teorema `mixed_iff` dá o teste exato pelas quatro desigualdades da R78, incorporando as novas orientações das suas folhas. [Posições críticas](Sumner_CriticalColumns.lean) · [Troca conjunta e máximo global](Sumner_TerminalPair.lean)

Há também uma garantia positiva para um vizinho sem folhas. Seja $Z$ um conjunto cujas posições satisfazem todas as exigências desse vizinho em relação ao núcleo fixo. Suponha $K_z\ge k$ em todo $Z$. Nas posições em que $K_z=k$, suponha $|F_z\cap Z|\le c$. Se $|Z|\ge 2c+2$, existe uma troca legal que acomoda $k$ folhas. De fato, algum $z\in Z$ tem pelo menos $c+1$ vizinhos da orientação exigida dentro de $Z$. Se o posto já excede $k$, qualquer um serve. Se vale $k$, algum deles escapa de $F_z$. Como $|F_z|\le K_z$, pode-se sempre usar $c=k$. Permanece em aberto como obter um conjunto desses sob as hipóteses gerais de H3. [Teoremas de contagem](Sumner_PairPool.lean)

## Uma árvore de 17 vértices num torneio de 32

Reutilizamos a árvore da R77, com nove vértices no núcleo e oito folhas. No novo torneio, o vértice 0 tem grau de saída 4 e dois triângulos dirigidos disjuntos garantem entradas em todo corte próprio após a exclusão de até um vértice. Junto com as propriedades da árvore verificadas na R77, isso satisfaz as hipóteses de H3. No núcleo inicial, o rótulo $i$ ocupa a posição $i$ e cabem sete folhas. [Perfil da árvore](../77/Sumner_DoubleProfile.lean) · [Torneio, cortes e cópia completa](Sumner_SevenSiteHost.lean)

| Quais imagens do núcleo podem mudar | Resultado a partir da colocação inicial |
|---|---|
| Um vértice qualquer | As 27 mudanças legais não triviais ficam em no máximo sete folhas. |
| Somente o pai 0 e seu vizinho 1 | Há cinco destinos para o pai e duas saídas legais do vizinho em cada um. Todos os dez pares ficam em sete folhas. |
| As duas extremidades juntas, rótulos 0, 1, 7 e 8 | Das 210 colocações legais, 74 acomodam sete folhas, 104 acomodam seis e 32 acomodam cinco. |
| Os dois vértices adjacentes 1 e 2 | Mover 1 para a posição 2 e 2 para a posição 12 libera a posição 1 para uma folha de saída do pai 8. As oito folhas cabem. |

A explicação da terceira linha é uma contagem de Hall. Fixadas as imagens dos cinco rótulos de 2 a 6, as arestas do núcleo obrigam as quatro extremidades a permanecer em $C=\{0,1,7,8,9,10,11\}$. As quatro folhas de saída dos pais 0 e 8 só podem usar as três vagas restantes em $C$. Toda imersão completa deve, portanto, mover pelo menos um dos cinco rótulos centrais, e precisa mudar no mínimo duas imagens do núcleo inicial. A última linha da tabela atinge esse mínimo. [Prova do bloqueio](Sumner_SevenSiteMoves.lean) · [Mínimo para imersões da árvore completa](Sumner_SevenSiteColumns.lean)

Para o par $(0,1)$ a descrição é ainda exata. Os destinos do pai formam $B=\{0,1,9,10,11\}$. Para cada $z\in B$, o posto provisório é oito, $J_z^*=\{0,1,5,6\}$ em etiquetas de folhas e $F_z=B\setminus\{z\}$. As duas posições legais para o vizinho 1 pertencem a $F_z$ e o posto cai a sete. No exemplo o máximo global é oito. Portanto, o exemplo distingue as trocas locais de uma escolha globalmente ótima sem resolver o caso de um hipotético máximo global deficiente. [Cinco destinos e dez pares em Lean](Sumner_SevenSiteColumns.lean)

## Verificação e continuidade

Os seis módulos compilaram com Lean 4.8.0. A auditoria dos 34 teoremas públicos encontrou apenas os axiomas-padrão propext, Classical.choice e Quot.sound. O kernel revalidou 107 declarações.

O teste independente em Python reconstruiu o torneio, verificou a conectividade antes e depois de cada exclusão e conferiu o mesmo certificado de cópia completa que o Lean. Para cada destino viável dos dois pares terminais nos quatro exemplos da R80 e no novo torneio, testou os 256 subconjuntos de folhas e verificou o efeito de excluir cada uma das 32 posições. A distribuição das 210 colocações vem da enumeração. A impossibilidade de atingir oito nessas colocações tem também uma prova de contagem em Lean. [Enumeração](verify_pair.py) · [Auditoria de axiomas](Sumner_Audit81.lean) · [Revalidação pelo kernel](Sumner_Replay81.lean) · [Log](verification.log)

Foram consultados o registro público do problema principal e de H3, as rodadas 14, 72, 73, 78 e 80, o teorema finito de Hall na Mathlib e a literatura clássica sobre emparelhamentos bipartidos. A relação entre posições obrigatórias e emparelhamentos máximos é clássica. Aqui a utilizamos para descrever todos os pares de imagens, certificar uma condição suficiente e delimitar a estratégia com um exemplo em H3. [Mathlib](https://github.com/leanprover-community/mathlib4/blob/v4.8.0/Mathlib/Combinatorics/Hall/Finite.lean) · [Decomposição de Dulmage–Mendelsohn](https://www.cse.iitm.ac.in/~meghana/matchings/bip-decomp.pdf) · [Critérios com um vértice móvel](../72/README.md) · [Quatro desigualdades](../78/README.md)

O próximo passo é partir de um vértice que ocupa uma posição necessária às folhas e seguir uma cadeia de deslocamentos no núcleo. A condição a provar é que, ao mover o último ocupante, todas as arestas do núcleo sejam preservadas e a posição liberada permita aumentar o emparelhamento das folhas. No exemplo a cadeia de posições é $1\to2\to12$. Para o problema geral falta demonstrar a existência de uma cadeia eficaz a partir de um suposto máximo global deficiente.

Com Lean 4.8.0 e as dependências anteriores do projeto já compiladas, a verificação é reproduzida por

```sh
python rodadas/34/verify.py rodadas/81 --cached
python rodadas/81/verify_pair.py
```
