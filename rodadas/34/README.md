# Rodada 34 · Primeiro ciclo após a rodada 33

O alvo continua sendo imergir qualquer árvore orientada de ordem $n\ge2$ em todo torneio de ordem $2n-2$.

| Opção considerada | Prioridade | Impacto | Decisão |
|---|---|---|---|
| Combinar certificados de ramos de estruturas diferentes ao redor de um sumidouro | Máxima | Alto | Formalizada |
| Expandir o censo do critério anterior até ordem 13 | Média | Médio | Adiada |
| Determinar se nove vértices já bastam para a árvore individual de ordem sete | Baixa | Médio | Adiada |

Se o primeiro ramo $D$ tem $m$ vértices e limite $a$, e o restante da floresta tem limite $b$, a união disjunta cabe em $\max(a,m+b)$ vértices. A razão é que uma cópia de $D$ ocupa exatamente $m$ posições. O lema `ForestBudget.pack` compõe qualquer quantidade de ramos por iteração. `zero_reserve` explicita quando basta a ordem da floresta. Se a floresta toda de ordem $m$ tem limite $p\ge m$, `common_sink` dá limite $2p$ para o grafo que acrescenta um sumidouro. Com um ponto de ligação por componente e $p=m$, obtemos exatamente a cota de Sumner. [Provas Lean](Sumner_ForestBudget.lean)

A regra de união já aparece antes do lema 2 de Ahmet Tahir Mat. A contribuição desta rodada é sua formalização no projeto e a composição com o sumidouro da rodada anterior. Foram consultados os fontes do projeto, a Mathlib 4.8.0, o artigo de Dross e Havet e o manuscrito de Mat. A construção só usa os vértices realmente ocupados. Uma reserva residual ainda impede alcançar a cota por esta regra. A próxima opção de maior alcance é aproveitar simultaneamente os dois lados de um pivô e permitir a escolha do pivô segundo os graus do torneio. [Mat, §3](https://doi.org/10.5281/zenodo.24663659) · [Dross e Havet](https://arxiv.org/abs/1812.05167) · [Rodada 33](../33/README.md)

Compilação no Lean 4.8.0, quatro consultas a `#print axioms` e revalidação das declarações pelo núcleo. A reprodução padrão recompila as dependências do projeto. A opção `--cached` reutiliza módulos anteriores já compilados. [Auditoria](Sumner_Audit34.lean) · [Saída da verificação](verification.log)

```sh
cd rodadas/09
lake env python3 ../34/verify.py ../34
```
