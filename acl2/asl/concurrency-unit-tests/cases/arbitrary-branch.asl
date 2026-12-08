func main() => integer
begin
    let choice = ARBITRARY: integer{0..1};
    let left = 3;
    let right = 5;
    let selected = if choice == 0 then left else right;
    return selected;
end;
