# Rodada 74 · A sétima folha com os três pais fixos

A conjectura de Sumner pede uma imersão de toda árvore orientada de ordem $n\ge2$ em todo torneio de ordem $2n-2$. Nesta rodada consideramos a árvore de 17 vértices com sete folhas, o torneio `Deep` de 32 vértices e a imersão de seis folhas da rodada 72. Já havia uma cópia completa que mudava a posição do pai 0. A questão era completar a imersão mantendo os pais 0, 1 e 9 nas suas posições originais. [Alvo oficial](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) · [Instância e imersão anteriores](../72/Sumner_Exchange17.lean) · [Busca por cadeias](../73/README.md)

## Duas mudanças simultâneas encaixam a última folha

Cada linha parte da colocação da linha anterior. Os deslocamentos na mesma linha ocorrem simultaneamente. O máximo é o número de folhas rotuladas que podem ser emparelhadas com posições livres compatíveis com as arestas da árvore.

| Colocação do núcleo | Posições disponíveis para o conjunto das cinco folhas dos pais 0 e 1 | Máximo entre as sete folhas |
|---|---|---:|
| Inicial, com os dez rótulos em suas próprias posições | 10, 11, 12 | 5 |
| Vértice 7 assume a posição 8 e vértice 8 assume a posição 26 | 7, 10, 11, 12 | 6 |
| Vértice 5 assume a posição 6 e vértice 6 assume a posição 16 | 5, 7, 10, 11, 12 | 7 |

A posição liberada 5 tem uma aresta para a posição 1 do torneio. O vértice 14 da árvore, a folha que aponta para o pai 1 e ainda faltava, ocupa essa posição. As outras seis folhas continuam nas posições anteriores. Ordenadas pelos rótulos de 0 a 16 da árvore, as imagens são

```text
0, 1, 2, 3, 4, 6, 16, 8, 26, 9, 12, 11, 10, 7, 5, 14, 13
```

A partir da colocação de seis folhas com o vértice 8 na posição 26, nenhuma cadeia simples que desloca um único rótulo interno preservando os pais consegue completar a árvore. Entre as que deslocam dois rótulos, as soluções são exatamente as que enviam 5 à posição 6 e 6 a um destino $z\in\{13,\ldots,31\}\setminus\{26\}$. São 18 destinos. A mesma construção funciona nas seis escolhas iniciais $t=26,\ldots,31$, com $z\ne t$. Isso dá 108 pares de destinos. Se $z\ge15$, podemos conservar as seis folhas da imersão intermediária em suas posições. O máximo sob qualquer rearranjo do núcleo que conserve as posições dos pais é, portanto, exatamente sete. [Cópias, preservação e minimalidade em Lean](Sumner_SecondHallMove.lean)

## O que se generaliza

Para quaisquer duas imersões $f,g$ do núcleo que coincidam nas imagens dos pais, denote por $r(f)$ o tamanho de um emparelhamento máximo das folhas e por $F(f)$ o conjunto de posições livres. Provamos

$$
r(g)\le r(f)+|F(g)\setminus F(f)|.
$$

De um emparelhamento ótimo para $g$, retiramos as folhas que usam posições recém-liberadas. Todas as demais ainda têm posições admissíveis para $f$. Uma cadeia que termina numa posição antes livre libera só uma posição antiga, logo pode ganhar no máximo uma folha, qualquer que seja seu comprimento. Com déficit inicial de duas folhas, o exemplo acima atinge o mínimo possível de duas cadeias desse tipo. [Provas gerais](Sumner_ReleasedSites.lean)

## Verificação e lacuna

Em Lean 4.8.0, `full_copies` verifica a injetividade e as 16 arestas da árvore original. `single_bound` e `two_iff` certificam a minimalidade e classificam as soluções de dois rótulos. A verificação independente em Python percorre todos os 301.378 pares de cadeia simples e destino a partir da colocação intermediária com $t=26$. Há 3.095 pares com o núcleo legal, dos quais 2.049 completam a árvore. O programa compara o emparelhamento por caminhos aumentantes com a contagem pelos três grupos de folhas e verifica cada cópia completa. [Enumeração](verify_second_move.py) · [Auditoria dos axiomas](Sumner_Audit74.lean) · [Reverificação pelo kernel](Sumner_Replay74.lean) · [Log](verification.log)

Reutilizamos o teorema finito de Hall da Mathlib, a cota por cobertura da rodada 72 e a construção de cadeias da rodada 73. Consultamos o registro das rodadas 71–73, o alvo e sua redução pública e o resultado de Kühn, Mycroft e Osthus para ordens suficientemente grandes. A contribuição específica é completar uma imersão prescrita e classificar suas cadeias mínimas neste torneio. [Mathlib](https://github.com/leanprover-community/mathlib4/blob/v4.8.0/Mathlib/Combinatorics/Hall/Finite.lean) · [Cobertura da rodada 72](../72/Sumner_TightExit.lean) · [Cadeias da rodada 73](../73/Sumner_RouteSearch.lean) · [Hipótese residual](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3) · [Kühn–Mycroft–Osthus](https://doi.org/10.1112/plms/pdq035)

O problema estrutural em aberto é garantir uma posição que melhore o emparelhamento e uma cadeia legal para liberá-la. O próximo teste é procurar, entre outras colocações de déficit um, um caso em que toda cadeia simples falhe apesar de existir uma cópia completa com os mesmos pais. Isso distinguiria a necessidade de combinar cadeias da necessidade de mudar um pai.

Para reproduzir, use o toolchain do projeto com a Mathlib 4.8.0 e execute a partir da raiz do repositório.

```sh
python rodadas/34/verify.py rodadas/74 --cached
python rodadas/74/verify_second_move.py
```
