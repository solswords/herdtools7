func main() => integer
begin
    let choice = ARBITRARY: integer{0..1};
    if choice == 0 then
        return 3;
    end;
    return 5;
end;
